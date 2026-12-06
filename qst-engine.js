/* Quellensteuer vs. NOV – Rechenkern (Rechenwerk, Steuerjahr 2026)
   Datenquellen:
   - window.QST_DATA / QST_GRID / QST_JUMP / QST_CHURCH: ESTV-Gesamtdatei Quellensteuertarife 2026 (Version 2026-03-04)
   - window.TAX / TAXGRID (saeule-3a-data.js): ESTV-Steuerrechner 2026, Kantonshauptort, ohne Kirchensteuer, ohne Kinder
   Reiner Rechenkern ohne DOM – im Browser und in Tests (quickjs) verwendbar. */
(function (root) {
  'use strict';

  var CANTONS = ['AG','AI','AR','BE','BL','BS','FR','GE','GL','GR','JU','LU','NE','NW','OW',
                 'SG','SH','SO','SZ','TG','TI','UR','VD','VS','ZG','ZH'];
  var CANTON_NAMES = {
    AG:'Aargau', AI:'Appenzell Innerrhoden', AR:'Appenzell Ausserrhoden', BE:'Bern',
    BL:'Basel-Landschaft', BS:'Basel-Stadt', FR:'Freiburg', GE:'Genf', GL:'Glarus',
    GR:'Graubünden', JU:'Jura', LU:'Luzern', NE:'Neuenburg', NW:'Nidwalden',
    OW:'Obwalden', SG:'St. Gallen', SH:'Schaffhausen', SO:'Solothurn', SZ:'Schwyz',
    TG:'Thurgau', TI:'Tessin', UR:'Uri', VD:'Waadt', VS:'Wallis', ZG:'Zug', ZH:'Zürich'
  };
  /* Kantone mit Jahresmodell: der Satz richtet sich nach dem Jahreslohn (ein 13. Monatslohn
     verändert den Satz nicht). Alle übrigen rechnen monatlich. */
  var YEAR_MODEL = { FR: 1, GE: 1, TI: 1, VD: 1, VS: 1 };

  var AHV_RATE = 0.053;          // AHV/IV/EO Arbeitnehmeranteil 2026
  var ALV_RATE = 0.011;          // ALV Arbeitnehmeranteil 2026
  var ALV_MAX = 148200;          // Höchstlohn ALV 2026
  var MAX_3A = 7258;             // Säule 3a Höchstabzug 2026 (mit Pensionskasse)
  var FED_CHILD = 6800;          // Kinderabzug direkte Bundessteuer 2026
  var ELTERTARIF = 263;          // Abzug vom Steuerbetrag pro Kind (Elterntarif), direkte Bundessteuer 2026

  /* Kantonaler Kinderabzug 2026 je Kind (Grundbetrag für minderjährige Kinder).
     BL kennt keinen Einkommensabzug, sondern 750 Fr. Abzug vom Steuerbetrag; VD rechnet
     mit Familienquotient (hier mit dem Zusatzabzug von 1'000 Fr. angenähert). */
  var CHILD_CANT = {
    AG: 9300, AI: 6000, AR: 5300, BE: 8300, BL: 0, BS: 9000, FR: 7100, GE: 13698,
    GL: 7200, GR: 9900, JU: 5700, LU: 8100, NE: 6200, NW: 6400, OW: 6200, SG: 7600,
    SH: 8400, SO: 9300, SZ: 10000, TG: 7400, TI: 11500, UR: 8500, VD: 1000, VS: 7860,
    ZG: 12600, ZH: 9400
  };
  var BL_CHILD_CREDIT = 750;

  function num(v) {
    if (typeof v === 'number') return isFinite(v) ? v : 0;
    if (v === null || v === undefined) return 0;
    var s = String(v).replace(/['’\s]/g, '').replace(/,/g, '.');
    var n = parseFloat(s);
    return isFinite(n) ? n : 0;
  }

  /* ---------- Quellensteuer ---------- */
  function qstMonthlyTax(canton, code, monthly) {
    var key = code.slice(0, 2);            /* Daten liegen ohne Kirchensteuer-Kennzeichen vor */
    var data = root.QST_DATA && root.QST_DATA[canton];
    if (!data || !data[key]) return 0;
    var grid = root.QST_GRID, vals = data[key], jumps = (root.QST_JUMP[canton] || {})[key] || [];
    var m = monthly;
    if (m <= 0) return 0;
    if (m <= grid[0]) return vals[0] / 20 * m / grid[0];
    var lo, hi;
    if (m >= grid[grid.length - 1]) {
      var a2 = grid[grid.length - 2], b2 = grid[grid.length - 1];
      var y02 = vals[vals.length - 2] / 20, y12 = vals[vals.length - 1] / 20;
      return y12 + (m - b2) * (y12 - y02) / (b2 - a2);
    }
    lo = 0; hi = grid.length - 1;
    while (hi - lo > 1) {
      var mid = (lo + hi) >> 1;
      if (grid[mid] <= m) lo = mid; else hi = mid;
    }
    var a = grid[lo], b = grid[hi], ya = vals[lo] / 20, yb = vals[hi] / 20;
    var jx = null;
    for (var i = 0; i < jumps.length; i++) {
      var x = jumps[i][0];
      if (a < x && x <= m) jx = jumps[i];
    }
    if (jx) {
      var xj = jx[0], yj = xj * jx[1] / 10000;
      return b > xj ? yj + (m - xj) * (yb - yj) / (b - xj) : yj;
    }
    return ya + (m - a) * (yb - ya) / (b - a);
  }

  function codeFor(status, children, church) {
    var c = Math.max(0, Math.min(9, Math.round(children || 0)));
    if (status === 'H' && c < 1) status = 'A';
    if (status !== 'A' && status !== 'B' && status !== 'C' && status !== 'H') status = 'A';
    return status + c + (church ? 'Y' : 'N');
  }

  /* Kirchensteuer-Aufschlag: zwei Stützwerte (tiefe/hohe Löhne), dazwischen linear */
  function churchFactor(pair, monthly) {
    var lo = pair[0], hi = pair[1];
    if (!isFinite(lo)) lo = 1;
    if (!isFinite(hi)) hi = lo;
    var t = (monthly - 10000) / 20000;
    t = t < 0 ? 0 : (t > 1 ? 1 : t);
    return lo + (hi - lo) * t;
  }
  function monthly0(o) { return Math.max(0, num(o.gross)) / 12; }

  function qstAnnual(o) {
    var canton = o.canton, gross = Math.max(0, num(o.gross));
    var code = codeFor(o.status, o.children, o.church);
    var has13 = !!o.thirteenth;
    var churchPair = root.QST_CHURCH[canton] || [1, 1];
    var factor = o.church ? churchFactor(churchPair, monthly0(o)) : 1;
    var tax, monthly, monthlyTax, december = null;
    if (has13 && !YEAR_MODEL[canton]) {
      monthly = gross / 13;
      factor = o.church ? churchFactor(churchPair, monthly) : 1;
      monthlyTax = qstMonthlyTax(canton, code, monthly);
      december = qstMonthlyTax(canton, code, monthly * 2);
      tax = monthlyTax * 11 + december;
    } else {
      monthly = gross / 12;
      monthlyTax = qstMonthlyTax(canton, code, monthly);
      tax = monthlyTax * 12;
    }
    tax = tax * factor;
    return {
      code: code, tax: tax, monthly: monthly, monthlyTax: monthlyTax * factor,
      december: december === null ? null : december * factor,
      rate: gross > 0 ? tax / gross * 100 : 0
    };
  }

  /* ---------- Ordentliche Steuer (NOV) ---------- */
  function ordTax(canton, taxable, married) {
    var grid = root.TAXGRID, arr = (root.TAX[canton] || {})[married ? 'm' : 's'];
    if (!arr || taxable <= 0) return 0;
    var n = grid.length;
    if (taxable >= grid[n - 1]) {
      var s = (arr[n - 1] - arr[n - 2]) / (grid[n - 1] - grid[n - 2]);
      return arr[n - 1] + (taxable - grid[n - 1]) * s;
    }
    var lo = 0, hi = n - 1;
    while (hi - lo > 1) {
      var mid = (lo + hi) >> 1;
      if (grid[mid] <= taxable) lo = mid; else hi = mid;
    }
    var a = grid[lo], b = grid[hi];
    return arr[lo] + (taxable - a) * (arr[hi] - arr[lo]) / (b - a);
  }

  /* NOV: steuerbares Einkommen und Steuer (Bund + Kanton + Gemeinde am Kantonshauptort) */
  function nov(o) {
    var canton = o.canton;
    var gross = Math.max(0, num(o.gross));
    var children = Math.max(0, Math.min(9, Math.round(num(o.children))));
    var married = o.status === 'B' || o.status === 'C';
    var p3a = Math.max(0, Math.min(MAX_3A, num(o.p3a)));
    var bvg = Math.max(0, num(o.bvg));
    var commuting = Math.max(0, num(o.commuting));
    var meals = Math.max(0, num(o.meals));
    var insurance = Math.max(0, num(o.insurance));
    var debt = Math.max(0, num(o.debtInterest));
    var mgmt = Math.max(0, num(o.assetMgmt));
    var donations = Math.max(0, num(o.donations));
    var childcare = Math.max(0, num(o.childcare));
    var extraIncome = Math.max(0, num(o.extraIncome));

    var ahv = gross * AHV_RATE;
    var alv = Math.min(gross, ALV_MAX) * ALV_RATE;
    var childCant = children * (CHILD_CANT[canton] || 0);
    var childFed = children * FED_CHILD;
    var deductions = ahv + alv + bvg + p3a + commuting + meals + insurance + debt + mgmt + donations + childcare;
    var taxable = Math.max(0, gross + extraIncome - deductions - childCant - childFed);
    var taxBefore = ordTax(canton, taxable, married);
    var relief = children * ELTERTARIF + (canton === 'BL' ? children * BL_CHILD_CREDIT : 0);
    var tax = Math.max(0, taxBefore - relief);

    return {
      taxable: taxable, tax: tax, taxBeforeRelief: taxBefore,
      ahv: ahv, alv: alv, bvg: bvg, p3a: p3a, commuting: commuting, meals: meals,
      insurance: insurance, debtInterest: debt, assetMgmt: mgmt, donations: donations,
      childcare: childcare, childCant: childCant, childFed: childFed,
      deductions: deductions + childCant + childFed,
      childRelief: relief, married: married,
      rate: gross > 0 ? tax / gross * 100 : 0
    };
  }

  /* ---------- Urteil ---------- */
  function verdict(o, q, n) {
    var gross = Math.max(0, num(o.gross));
    var extra = Math.max(0, num(o.extraIncome));
    var wealth = Math.max(0, num(o.wealth));
    var diff = q.tax - n.tax;              // positiv = NOV ist günstiger
    var obligatory = null, reason = '';
    if (gross >= 120000) {
      obligatory = true;
      reason = 'Bruttoeinkommen ab 120\'000 Fr.: Die NOV wird von Amtes wegen durchgeführt (Art. 89 Abs. 1 lit. a DBG, Art. 9 QStV).';
    } else if (extra > 0) {
      obligatory = true;
      reason = 'Sie haben Einkünfte, die nicht der Quellensteuer unterliegen: Die NOV ist obligatorisch (Art. 89 Abs. 1 lit. b DBG).';
    } else if (wealth > 0) {
      obligatory = true;
      reason = 'Sie haben steuerbares Vermögen: Die NOV ist obligatorisch (Art. 89 Abs. 1 lit. b DBG bzw. kantonales Recht).';
    } else {
      obligatory = false;
      reason = '';
    }
    return {
      obligatory: obligatory, reason: reason, diff: diff,
      advantage: diff > 0, worthIt: diff > 0,
      bandwidth: Math.abs(diff) < 200
    };
  }

  function classify(o) {
    var q = qstAnnual(o), n = nov(o), v = verdict(o, q, n);
    return { qst: q, nov: n, verdict: v };
  }

  root.CHQST = {
    CANTONS: CANTONS, CANTON_NAMES: CANTON_NAMES, YEAR_MODEL: YEAR_MODEL,
    CHILD_CANT: CHILD_CANT, MAX_3A: MAX_3A, FED_CHILD: FED_CHILD,
    qstMonthlyTax: qstMonthlyTax, qstAnnual: qstAnnual, ordTax: ordTax, nov: nov,
    verdict: verdict, classify: classify, codeFor: codeFor, num: num
  };
})(typeof window !== 'undefined' ? window : globalThis);
