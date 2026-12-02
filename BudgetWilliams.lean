/-
Copyright (c) 2026 Daniel M. Borkhus. Licensed under the Apache License, Version 2.0.
-/
module

public import SHWinWin
public import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Log

/-!
# Williams's witness-circuit argument for a generic size budget

`witnessLanguage_not_mem_SIZE_of_budget` (L) is cslib-frontier's
`LinearReduction.witnessLanguage_not_mem_SIZE` (`AlgorithmsToLowerBounds/LinearSize.lean`,
Samuel Schlesinger and Olivia Daniels) with the size budget `C · n + C` replaced by
`C · b n + C` for a polynomial-time unary budget `b`, and the sub-exponential CircuitSAT decider
replaced by any total decider with time `2 ^ G(size)` times a polynomial in the encoding length.
The hypothesis is that `G` is at most `n / 4` on every circuit size up to the query-circuit
bound `queryBound b L A n = A · (n + 1 + b (L · (n + 1)))`.

The witness language depends only on the reduction, so one `E^NP` language works for every
budget at once (`exists_mem_ENP_forall_budget`). Corollaries:

* (P) a power-saving 3-SAT algorithm `2 ^ O(μ^p)` gives, for every rational `δ < (1 - p)/p`,
  `L ∉ SIZE(C · n ⌊n^δ⌋ + C)` for every `C`, with one language `L` for all `δ`;
* (N) `2 ^ (μ / (A log μ))` algorithms for every `A` give `L ∉ SIZE(C · n log n + C)`, and the
  win-win `(∃ A, 3-SAT ∉ TIME(2 ^ (μ / (A log μ)) · poly)) ∨ E^NP ⊄ SIZE(O(n log n))`;
* (Sanity) `SHWinWin.exists_mem_ENP_not_mem_SIZE_pow_of_not_SH` re-derived from (P).
-/

@[expose] public section

namespace BudgetWilliams

open Cslib Cslib.Complexity Cslib.Circuits Cslib.Circuits.Boolean Turing.MultiTapeTM Filter
open Cslib.Complexity.AlgorithmsToLowerBounds

/-! ### The generic lemma (L) -/

/-- A total CircuitSAT decider whose time is `c · (2 ^ G(size) · (|enc| + 1) ^ e) + c`. -/
def TotalDecider (G : ℕ → ℝ) : Prop :=
  ∃ (sat : (Σ n, Circuit signature n 1) → Bool) (TS SS : (Σ n, Circuit signature n 1) → ℕ)
    (c e : ℕ), ComputableInO sat (Boolean.encCircuit 1) encBool TS SS ∧
    (∀ x, sat x = true ↔ x ∈ CircuitSAT) ∧
    ∀ x, (TS x : ℝ) ≤ c * (2 ^ G x.2.size * (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) + c

/-- The query-circuit size bound for input length `n`: a reduction with linear constant `L` and
witness-circuit budget `C · b + C` gives query circuits of at most this many gates, with
`L = lin + 2` and `A = lin + 3 C + 23`. -/
def queryBound (b : ℕ → ℕ) (L A n : ℕ) : ℕ := A * (n + 1 + b (L * (n + 1)))

/-- **(L) The algorithmic method for a generic budget.** Let `R` be a `LinearReduction` of a
language outside `NTIME (2 ^ n / (n + 1) ^ k)`, `b` a monotone, polynomially bounded,
polynomial-time unary budget, and `G` the exponent of a total CircuitSAT decider. If `G` is
eventually at most `n / 4` on every size up to the query bound, then the witness language has no
circuits of size `C · b n + C`. -/
theorem witnessLanguage_not_mem_SIZE_of_budget {H : Set (List Bool)} (R : LinearReduction H)
    {k : ℕ} (hHnot : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k))
    {G : ℕ → ℝ} (hdec : TotalDecider G)
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary) (hbmono : Monotone b)
    (hbpoly : PolynomiallyBounded b) (C : ℕ)
    (hG : ∀ᶠ n : ℕ in atTop,
      ∀ s ≤ queryBound b (R.lin + 2) (R.lin + 3 * C + 23) n, G s ≤ (n : ℝ) / 4) :
    (R.witnessLanguage : Language Bool) ∉ SIZE (fun n => C * b n + C) := by
  -- Adapted from cslib-frontier `LinearReduction.witnessLanguage_not_mem_SIZE`
  -- (`AlgorithmsToLowerBounds/LinearSize.lean`, Samuel Schlesinger and Olivia Daniels).
  obtain ⟨sat, TS, SS, c0, e, hsatO, hspec, hTS⟩ := hdec
  intro hwit
  apply hHnot
  set QB : ℕ → ℕ := queryBound b (R.lin + 2) (R.lin + 3 * C + 23) with hQB
  -- the gate budget of the guessed circuit
  obtain ⟨s, hs_def⟩ : ∃ s : List Bool → ℕ, ∀ x, s x =
      C * b (2 * x.length + 1 + R.variableBits x) + C + 2 := ⟨_, fun _ => rfl⟩
  have hs : ComputableInPolyTime s encBits encUnary := by
    have hvb := R.variableBits_polyTime
    have hlen : ComputableInPolyTime (fun x : List Bool => x.length) encBits encUnary := by
      fun_prop
    have hfun : s = fun x : List Bool =>
        C * b (2 * x.length + 1 + R.variableBits x) + C + 2 :=
      funext hs_def
    rw [hfun]
    fun_prop
  have hHeq := R.smallWitnessLanguage_eq_of_slice_complexity_le (s := s) fun x _ => by
    rw [hs_def, ← length_delimit]
    exact Nat.add_le_add_right (hwit _) 2
  -- the size of the query circuits
  have hsize_query : ∀ x : List Bool, (R.decoder x).size + 3 * s x + 17 ≤ QB x.length := by
    intro x
    set n := x.length
    have hD := R.size_decoder_le x
    have hv := R.variableBits_le x
    have hm : 2 * n + 1 + R.variableBits x ≤ (R.lin + 2) * (n + 1) := by nlinarith
    have hbm := hbmono hm
    set Bv := b ((R.lin + 2) * (n + 1))
    rw [hs_def, hQB, queryBound]
    have h3 : C * b (2 * n + 1 + R.variableBits x) ≤ C * Bv := Nat.mul_le_mul_left C hbm
    nlinarith [Nat.zero_le (C * Bv), Nat.zero_le (R.lin * n), Nat.zero_le (C * n),
      Nat.zero_le (R.lin * Bv), Nat.zero_le Bv, Nat.zero_le n]
  -- the time bound
  have hQBpoly : PolynomiallyBounded QB := by
    have hfun : QB = fun n => (R.lin + 3 * C + 23) * (n + 1 + b ((R.lin + 2) * (n + 1))) :=
      funext fun _ => rfl
    rw [hfun]
    fun_prop
  obtain ⟨Benc, hBenc, hlenBound⟩ := exists_polynomiallyBounded_length_encCircuit 1
    (q := fun n => R.lin * n + R.lin) (g := QB) (by fun_prop) hQBpoly
  obtain ⟨T, hT_def⟩ : ∃ T : ℕ → ℕ, ∀ n, T n =
      (Finset.range (QB n + 1)).sup (fun s => ⌈G s⌉₊) := ⟨_, fun _ => rfl⟩
  obtain ⟨t, ht_def⟩ : ∃ t : ℕ → ℕ, ∀ n,
      t n = c0 * (2 ^ T n * (Benc n + 1) ^ e) + c0 := ⟨_, fun _ => rfl⟩
  have ht : ∀ x (c : Σ n, Circuit signature n 1), c.1 = R.addressBits x →
      c.2.size ≤ (R.decoder x).size + 3 * s x + 17 → TS c ≤ t (encBits x).length := by
    intro x c hc1 hcs
    simp only [encBits_apply]
    set n := x.length with hn
    have hq : c.1 ≤ R.lin * n + R.lin := hc1 ▸ R.addressBits_le x
    have hsz : c.2.size ≤ QB n := hcs.trans (hsize_query x)
    have hlen := hlenBound n c hq hsz
    have h1 := hTS c
    have hexp : G c.2.size ≤ (T n : ℝ) := by
      rw [hT_def]
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast Finset.le_sup (f := fun s => ⌈G s⌉₊)
        (Finset.mem_range.2 (Nat.lt_succ_of_le hsz))
    have hpow : (2 : ℝ) ^ G c.2.size ≤ (2 : ℝ) ^ T n := by
      have := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hexp
      rwa [Real.rpow_natCast] at this
    have hlenr : ((Boolean.encCircuit 1 c).length : ℝ) + 1 ≤ (Benc n : ℝ) + 1 := by
      have : ((Boolean.encCircuit 1 c).length : ℝ) ≤ (Benc n : ℝ) := by exact_mod_cast hlen
      linarith
    have h2 : (TS c : ℝ) ≤ (c0 : ℝ) * ((2 : ℝ) ^ T n * ((Benc n : ℝ) + 1) ^ e) + c0 :=
      h1.trans (by gcongr)
    rw [ht_def]
    exact_mod_cast h2
  have hq := R.addressBits_polyTime
  have hr := R.variableBits_polyTime
  obtain ⟨P, hP, hNTIME⟩ := AlgorithmsToLowerBounds.smallWitnessLanguage_mem_NTIME_of_polyTime
    (D := R.decoder) (s := s) (enc := encBits) (t := t) (sat := sat) (TS := TS) (SS := SS)
    hq hr hs R.decoder_polyTime hsatO hspec ht
  rw [hHeq] at hNTIME
  refine NTIME_mono_of_eventually_le ?_ hNTIME
  have henv := PolynomiallyBounded.eventually_add_two_pow_half_mul_le_div_pow
    (p := fun n => P n + c0) (q := fun n => c0 * (Benc n + 1) ^ e) (by fun_prop) (by fun_prop) k
  filter_upwards [henv, hG, eventually_ge_atTop 3] with n hn hex hlarge
  rw [ht_def]
  apply le_trans _ hn
  have hTn : T n ≤ n / 2 := by
    rw [hT_def]
    refine Finset.sup_le fun s hs => ?_
    rw [Nat.ceil_le]
    refine (hex s (Nat.lt_succ_iff.1 (Finset.mem_range.1 hs))).trans ?_
    have hnat : n ≤ 4 * (n / 2) := by omega
    have : (n : ℝ) ≤ 4 * ((n / 2 : ℕ) : ℝ) := by exact_mod_cast hnat
    linarith
  have hpow : 2 ^ T n ≤ 2 ^ (n / 2) := Nat.pow_le_pow_right (by decide) hTn
  simpa only [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm, Nat.mul_assoc, Nat.mul_left_comm,
    Nat.mul_comm] using Nat.add_le_add_left (Nat.mul_le_mul_left (c0 * (Benc n + 1) ^ e) hpow)
      (P n + c0)

/-- A budget `b` admits savings when, for all constants `L` and `A`, some total CircuitSAT decider
has exponent eventually at most `n / 4` up to `queryBound b L A n`. The decider may depend on
`L` and `A`. -/
def BudgetSaving (b : ℕ → ℕ) : Prop :=
  ∀ L A : ℕ, ∃ G : ℕ → ℝ, TotalDecider G ∧
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ queryBound b L A n, G s ≤ (n : ℝ) / 4

/-- **(L′) One language for every budget.** Some `E^NP` language is outside
`SIZE (C · b n + C)` for every `C` and every admissible budget `b` with savings. -/
theorem exists_mem_ENP_forall_budget :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ b : ℕ → ℕ, ComputableInPolyTime b encUnary encUnary → Monotone b →
        PolynomiallyBounded b → BudgetSaving b → ∀ C : ℕ, L ∉ SIZE (fun n => C * b n + C) := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  refine ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP, fun b hb hmono hpoly hsave C => ?_⟩
  obtain ⟨G, hdec, hG⟩ := hsave (R.lin + 2) (R.lin + 3 * C + 23)
  exact witnessLanguage_not_mem_SIZE_of_budget R hHnot hdec hb hmono hpoly C hG

/-! ### Helpers for power budgets -/

/-- `SHWinWin.budget_exponent_eventually` with a general power `r` in place of `1 + 1/j`. -/
theorem exponent_eventually {p r : ℝ} (hrp : r * p < 1) (C A : ℝ) :
    ∀ᶠ n : ℕ in atTop, C * (A * (n : ℝ) ^ r) ^ p ≤ (n : ℝ) / 4 := by
  set q : ℝ := r * p with hq
  set K : ℝ := |C| * |A| ^ p with hK
  have hK0 : 0 ≤ K := by positivity
  have htend : Tendsto (fun n : ℕ => (n : ℝ) ^ (1 - q)) atTop atTop :=
    (tendsto_rpow_atTop (by linarith)).comp tendsto_natCast_atTop_atTop
  filter_upwards [htend.eventually_ge_atTop (4 * K), eventually_ge_atTop 1] with n hn hn1
  have hx : (0 : ℝ) < n := by exact_mod_cast hn1
  have hbound : C * (A * (n : ℝ) ^ r) ^ p ≤ K * (n : ℝ) ^ q := by
    calc C * (A * (n : ℝ) ^ r) ^ p ≤ |C * (A * (n : ℝ) ^ r) ^ p| := le_abs_self _
      _ = |C| * |(A * (n : ℝ) ^ r) ^ p| := abs_mul _ _
      _ ≤ |C| * |A * (n : ℝ) ^ r| ^ p :=
          mul_le_mul_of_nonneg_left (Real.abs_rpow_le_abs_rpow _ _) (abs_nonneg _)
      _ = K * (n : ℝ) ^ q := by
          rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg hx.le _),
            Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg hx.le _), ← Real.rpow_mul hx.le]
          simp only [hK, hq]; ring
  refine hbound.trans ?_
  have hnq : 0 ≤ (n : ℝ) ^ q := Real.rpow_nonneg hx.le _
  calc K * (n : ℝ) ^ q ≤ ((n : ℝ) ^ (1 - q) / 4) * (n : ℝ) ^ q :=
        mul_le_mul_of_nonneg_right (by linarith) hnq
    _ = (n : ℝ) / 4 := by
        rw [div_mul_eq_mul_div, ← Real.rpow_add hx]; simp

theorem nthRoot_monotone {q : ℕ} (hq : q ≠ 0) : Monotone (Nat.nthRoot q) := fun _ _ hab =>
  (Nat.le_nthRoot_iff hq).2 ((Nat.pow_nthRoot_le (Or.inl hq)).trans hab)

/-- As cslib-frontier's `Nat.cast_nthRoot_le_rpow`
(`Foundations/Analysis/SpecialFunctions/NthRoot.lean`, Samuel Schlesinger). -/
theorem cast_nthRoot_le_rpow {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (Nat.nthRoot q m : ℝ) ≤ (m : ℝ) ^ (1 / (q : ℝ)) := by
  have h : (Nat.nthRoot q m : ℝ) ^ q ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_nthRoot_le (n := q) (a := m) (Or.inl hq)
  have h' := Real.rpow_le_rpow (by positivity) h (by positivity : (0 : ℝ) ≤ 1 / (q : ℝ))
  rw [one_div, Real.pow_rpow_inv_natCast (by positivity) hq] at h'
  rwa [one_div]

/-- **Savings for power-type deciders.** If `b m ≤ m · m^δ` and `(1 + δ) p < 1`, the exponent
`c · (s + 1)^p` is eventually at most `n / 4` up to every query bound. -/
theorem savings_of_rpow {p δ : ℝ} (hp : 0 ≤ p) (hδ : 0 ≤ δ) (hδp : (1 + δ) * p < 1)
    {b : ℕ → ℕ} (hbb : ∀ m, (b m : ℝ) ≤ m * (m : ℝ) ^ δ) (c0 L A : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ s ≤ queryBound b L A n, (c0 : ℝ) * ((s : ℝ) + 1) ^ p ≤ (n : ℝ) / 4 := by
  set K0 : ℝ := (A : ℝ) + A * ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ δ + 1 with hK0
  set K : ℝ := K0 * 2 ^ (1 + δ) with hK
  have hev := exponent_eventually hδp c0 K
  filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1 s hs
  set N : ℝ := (n : ℝ) + 1 with hN
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hN1 : (1 : ℝ) ≤ N := by linarith
  have hN0 : (0 : ℝ) < N := by linarith
  set Rt : ℝ := N ^ δ with hRt
  have hR1 : (1 : ℝ) ≤ Rt := Real.one_le_rpow hN1 hδ
  have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg _
  have hA0 : (0 : ℝ) ≤ A := Nat.cast_nonneg _
  -- the budget term
  have hbL : (b (L * (n + 1)) : ℝ) ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ δ * (N * Rt) := by
    have h1 := hbb (L * (n + 1))
    have hc : ((L * (n + 1) : ℕ) : ℝ) = L * N := by push_cast; ring
    rw [hc] at h1
    have h2 : (L * N : ℝ) ^ δ ≤ ((L : ℝ) + 1) ^ δ * Rt := by
      rw [Real.mul_rpow hL0 hN0.le]
      gcongr; linarith
    calc (b (L * (n + 1)) : ℝ) ≤ L * N * (L * N) ^ δ := h1
      _ ≤ ((L : ℝ) + 1) * N * (((L : ℝ) + 1) ^ δ * Rt) := by
          gcongr
          linarith
      _ = ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ δ * (N * Rt) := by ring
  have hP : N ≤ N * Rt := le_mul_of_one_le_right hN0.le hR1
  have hP1 : (1 : ℝ) ≤ N * Rt := hN1.trans hP
  have hs' : (s : ℝ) ≤ A * (N + b (L * (n + 1))) := by
    have : (s : ℝ) ≤ ((queryBound b L A n : ℕ) : ℝ) := by exact_mod_cast hs
    simpa [queryBound, N, add_assoc] using this
  have hsK0 : (s : ℝ) + 1 ≤ K0 * (N * Rt) := by
    have hLL : (0 : ℝ) ≤ ((L : ℝ) + 1) * ((L : ℝ) + 1) ^ δ := by positivity
    have e1 : (A : ℝ) * N ≤ A * (N * Rt) := mul_le_mul_of_nonneg_left hP hA0
    have e2 : (A : ℝ) * b (L * (n + 1)) ≤ A * (((L : ℝ) + 1) * ((L : ℝ) + 1) ^ δ * (N * Rt)) :=
      mul_le_mul_of_nonneg_left hbL hA0
    rw [hK0]
    nlinarith
  have hNR : N * Rt ≤ 2 ^ (1 + δ) * (n : ℝ) ^ (1 + δ) := by
    have h1 : N * Rt = N ^ (1 + δ) := by rw [Real.rpow_add hN0, Real.rpow_one]
    have h2 : N ≤ 2 * n := by linarith
    rw [h1, ← Real.mul_rpow (by norm_num) (by linarith)]
    exact Real.rpow_le_rpow hN0.le h2 (by linarith)
  have hsK : (s : ℝ) + 1 ≤ K * (n : ℝ) ^ (1 + δ) := by
    have hK00 : 0 ≤ K0 := by positivity
    calc (s : ℝ) + 1 ≤ K0 * (N * Rt) := hsK0
      _ ≤ K0 * (2 ^ (1 + δ) * (n : ℝ) ^ (1 + δ)) := mul_le_mul_of_nonneg_left hNR hK00
      _ = K * (n : ℝ) ^ (1 + δ) := by rw [hK]; ring
  refine le_trans ?_ hn
  gcongr

/-! ### (P) Power savings, explicit exponent -/

/-- The budget `n · ⌊n^{a/q}⌋`, computed as `n · ⌊(n^a)^{1/q}⌋`. -/
def rootBudget (a q n : ℕ) : ℕ := n * Nat.nthRoot q (n ^ a)

/-- A power-`p` 3-SAT algorithm gives a total CircuitSAT decider with exponent `c · (size + 1)^p`.
(Tseitin through `CircuitCounting.computableInPolyTime_toSatCNF`; the proof of SHWinWin's (a)
and (b), from the 3-SAT algorithm instead of `¬ SH`.) -/
theorem totalDecider_of_KSAT {p : ℝ} (hp : 0 < p)
    (hdec : DecidableInPowerExpTime (KSAT 3) encCNF (fun φ => φ.numVars + φ.length) p) :
    ∃ c0 : ℕ, TotalDecider (fun s => (c0 : ℝ) * ((s : ℝ) + 1) ^ p) := by
  have hfan : ∀ c : Σ n, Circuit signature n 1, c.2.FanInAtMost 2 := fun c =>
    Program.fanInAtMost_iff.mpr fun j => by
      cases (c.2.program.lines j).op with
      | const b => cases b <;> decide
      | _ => decide
  let red : (Σ n, Circuit signature n 1) → Logic.PL.CNF ℕ :=
    fun c => Frontier.Compiler.toSatCNF c.2 Boolean.interpretation
  have hred : ComputableInPolyTime red (Boolean.encCircuit 1) encCNF :=
    CircuitCounting.computableInPolyTime_toSatCNF (σ := Boolean.signature) Boolean.encOp
      Boolean.interpretation
  have hmem : ∀ c, c ∈ CircuitSAT ↔ red c ∈ KSAT 3 := fun ⟨n, c⟩ => by
    simp only [red, KSAT, Set.mem_ofPred_eq, Frontier.Compiler.satisfiable_toSatCNF_iff]
    exact ⟨fun hc => ⟨fun cl hcl =>
        Frontier.Compiler.length_le_of_mem_toCNF Boolean.interpretation _ (hfan ⟨n, c⟩) hcl, hc⟩,
      fun hc => hc.2⟩
  have hsize : ∀ c, (((red c).numVars + (red c).length : ℕ) + 1 : ℝ) ≤
      ((25 : ℕ) + 1 : ℝ) * ((c.2.size : ℝ) + 1) ^ (1 : ℝ) := fun c => by
    have hv := Frontier.Compiler.numVars_toCNF_le Boolean.interpretation (fun _ b => b) (hfan c)
    have hl := Frontier.Compiler.length_toCNF_le_numVars Boolean.interpretation (fun _ b => b)
      (hfan c)
    change (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).numVars ≤ _ at hv
    have : (red c).numVars + (red c).length ≤ 25 * c.2.size + 25 := by
      change (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).numVars +
        (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).length ≤ _
      norm_num at hv hl
      omega
    rw [Real.rpow_one]
    have h' : (((red c).numVars + (red c).length : ℕ) : ℝ) ≤ 25 * (c.2.size : ℝ) + 25 := by
      exact_mod_cast this
    push_cast at h' ⊢
    linarith
  have hT := DecidableInPowerExpTime.of_polyTime_reduction (b := 1) (K := 25)
    (μA := fun c : Σ n, Circuit signature n 1 => c.2.size)
    (μB := fun φ : Logic.PL.CNF ℕ => φ.numVars + φ.length) hred hmem hsize zero_le_one hp.le hdec
  rw [one_mul] at hT
  obtain ⟨C, e, hT⟩ := hT
  obtain ⟨g, t, c, hg, hA, ht⟩ := hT.exists_computableInO
  refine ⟨max c C, g, t, t, max c C, e, hg, fun x => (hA x).symm, fun x => ?_⟩
  have h1 := ht x
  have hy : 0 ≤ ((x.2.size : ℝ) + 1) ^ p := by positivity
  have hcC : (c : ℝ) ≤ (max c C : ℕ) := by exact_mod_cast le_max_left c C
  have hC : (C : ℝ) ≤ (max c C : ℕ) := by exact_mod_cast le_max_right c C
  have h2 : (2 : ℝ) ^ ((C : ℝ) * ((x.2.size : ℝ) + 1) ^ p) ≤
      (2 : ℝ) ^ (((max c C : ℕ) : ℝ) * ((x.2.size : ℝ) + 1) ^ p) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (mul_le_mul_of_nonneg_right hC hy)
  have hL : (0 : ℝ) ≤ (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e := by positivity
  have h3 := mul_le_mul_of_nonneg_right h2 hL
  have h4 : (c : ℝ) * ((2 : ℝ) ^ ((C : ℝ) * ((x.2.size : ℝ) + 1) ^ p) *
      (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) ≤
      ((max c C : ℕ) : ℝ) * ((2 : ℝ) ^ (((max c C : ℕ) : ℝ) * ((x.2.size : ℝ) + 1) ^ p) *
      (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) :=
    mul_le_mul hcC h3 (by positivity) (by positivity)
  simp only at h1
  linarith

/-- **(P)** A 3-SAT algorithm with power `p` gives one `E^NP` language outside
`SIZE (C · n ⌊n^{a/q}⌋ + C)` for every `C` and every rational `a / q < (1 - p) / p`. -/
theorem exists_mem_ENP_not_mem_SIZE_rootBudget {p : ℝ} (hp : 0 < p)
    (hdec : DecidableInPowerExpTime (KSAT 3) encCNF (fun φ => φ.numVars + φ.length) p) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ a q : ℕ, 0 < q → (a / q : ℝ) < (1 - p) / p →
        ∀ C : ℕ, L ∉ SIZE (fun n => C * rootBudget a q n + C) := by
  obtain ⟨c0, hT⟩ := totalDecider_of_KSAT hp hdec
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  refine ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP, fun a q hq hδ C => ?_⟩
  have hq0 : q ≠ 0 := by omega
  have hδ0 : (0 : ℝ) ≤ a / q := by positivity
  have hδp : (1 + (a / q : ℝ)) * p < 1 := by
    rw [lt_div_iff₀ hp] at hδ
    linarith
  have hmono : Monotone (rootBudget a q) := fun x y hxy =>
    Nat.mul_le_mul hxy (nthRoot_monotone hq0 (Nat.pow_le_pow_left hxy a))
  have hpoly : PolynomiallyBounded (rootBudget a q) := by
    refine polynomiallyBounded_iff_le.2 ⟨1, a + 1, fun n => ?_⟩
    have hr : Nat.nthRoot q (n ^ a) ≤ n ^ a :=
      (Nat.le_self_pow hq0 _).trans (Nat.pow_nthRoot_le (Or.inl hq0))
    have : n * n ^ a ≤ (n + 1) ^ (a + 1) := by
      rw [← pow_succ']; exact Nat.pow_le_pow_left (Nat.le_succ n) _
    unfold rootBudget
    calc n * Nat.nthRoot q (n ^ a) ≤ n * n ^ a := Nat.mul_le_mul_left n hr
      _ ≤ 1 * (n + 1) ^ (a + 1) := by rw [one_mul]; exact this
  have hpt : ComputableInPolyTime (rootBudget a q) encUnary encUnary :=
    ComputableInPolyTime.unary_mul' ComputableInPolyTime.id'
      (ComputableInPolyTime.unary_nthRoot' (ComputableInPolyTime.const q)
        (ComputableInPolyTime.unary_pow a))
  have hbb : ∀ m, (rootBudget a q m : ℝ) ≤ m * (m : ℝ) ^ (a / q : ℝ) := fun m => by
    unfold rootBudget
    push_cast
    refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
    have h1 := cast_nthRoot_le_rpow hq0 (m ^ a)
    push_cast at h1
    rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div] at h1
    exact h1
  exact witnessLanguage_not_mem_SIZE_of_budget R hHnot hT hpt hmono hpoly C
    (savings_of_rpow hp.le hδ0 hδp hbb c0 _ _)

/-- **(P), from `¬ SH`.** The power `p` is a 3-SAT power saving given by `¬ SH`. -/
theorem exists_mem_ENP_not_mem_SIZE_rootBudget_of_not_SH (h : ¬ SH) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      DecidableInPowerExpTime (KSAT 3) encCNF (fun φ => φ.numVars + φ.length) p ∧
      ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
        ∀ a q : ℕ, 0 < q → (a / q : ℝ) < (1 - p) / p →
          ∀ C : ℕ, L ∉ SIZE (fun n => C * rootBudget a q n + C) := by
  rw [SH_iff_KSAT (le_refl 3)] at h
  push Not at h
  obtain ⟨p, hp0, hp1, hdec⟩ := h
  exact ⟨p, hp0, hp1, hdec, exists_mem_ENP_not_mem_SIZE_rootBudget hp0 hdec⟩

/-! ### (N) The `n log n` budget -/

/-- The time `2 ^ (μ / (A log₂ (μ + 2)))` times a polynomial in the encoding length. -/
noncomputable def nlogTime (A e μ len : ℕ) : ℝ :=
  (2 : ℝ) ^ ((μ : ℝ) / (A * Real.logb 2 ((μ : ℝ) + 2))) * ((len : ℝ) + 1) ^ e

/-- The budget `n ⌊log₂ n⌋`. -/
def nlogBudget (n : ℕ) : ℕ := n * Nat.log 2 n

theorem nlogBudget_polyTime : ComputableInPolyTime nlogBudget encUnary encUnary :=
  ComputableInPolyTime.unary_mul' ComputableInPolyTime.id' ComputableInPolyTime.unary_log_two

theorem nlogBudget_monotone : Monotone nlogBudget := fun _ _ h =>
  Nat.mul_le_mul h (Nat.log_mono_right h)

theorem nlogBudget_polynomiallyBounded : PolynomiallyBounded nlogBudget := by
  refine polynomiallyBounded_iff_le.2 ⟨1, 2, fun n => ?_⟩
  have := Nat.log_le_self 2 n
  unfold nlogBudget
  nlinarith

/-- **Savings for the `n log n` budget.** For all constants `L` and `A₀` there is `A > 0` with
`μ / (A log₂ (μ + 2)) ≤ n / 4` for every `μ` up to the query bound, eventually. -/
theorem savings_nlog (L A₀ : ℕ) : ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop,
    ∀ μ ≤ queryBound nlogBudget L A₀ n,
      (μ : ℝ) / (A * Real.logb 2 ((μ : ℝ) + 2)) ≤ (n : ℝ) / 4 := by
  set K : ℕ := A₀ * (4 * L + 6) with hK
  refine ⟨8 * K + 1, by omega, ?_⟩
  filter_upwards [eventually_ge_atTop (max 16 (2 * (L + 1)))] with n hn μ hμ
  have hn16 : 16 ≤ n := le_of_max_le_left hn
  have hnL : 2 * (L + 1) ≤ n := le_of_max_le_right hn
  have hnr : (16 : ℝ) ≤ n := by exact_mod_cast hn16
  have hn0 : (0 : ℝ) < n := by linarith
  set lg : ℝ := Real.logb 2 n with hlg
  have hlg4 : 4 ≤ lg := by
    have : Real.logb 2 (16 : ℝ) ≤ lg := Real.logb_le_logb_of_le (by norm_num) (by norm_num) hnr
    have h16 : Real.logb 2 (16 : ℝ) = 4 := by
      rw [show (16 : ℝ) = 2 ^ (4 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one] <;>
        norm_num
    linarith
  set x : ℝ := (μ : ℝ) with hx
  have hx0 : 0 ≤ x := Nat.cast_nonneg _
  have hA : (0 : ℝ) < ((8 * K + 1 : ℕ) : ℝ) := by positivity
  have hlx1 : 1 ≤ Real.logb 2 (x + 2) := by
    have := Real.logb_le_logb_of_le (b := 2) (by norm_num) (by norm_num) (by linarith : (2 : ℝ) ≤ x + 2)
    rwa [Real.logb_self_eq_one (by norm_num)] at this
  have hden0 : 0 < ((8 * K + 1 : ℕ) : ℝ) * Real.logb 2 (x + 2) := by positivity
  by_cases hsmall : x ≤ (n : ℝ) / 4
  · refine le_trans ?_ hsmall
    rw [div_le_iff₀ hden0]
    have h1 : (1 : ℝ) ≤ ((8 * K + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ 8 * K + 1)
    have h2 : (1 : ℝ) ≤ ((8 * K + 1 : ℕ) : ℝ) * Real.logb 2 (x + 2) := by nlinarith
    nlinarith [mul_le_mul_of_nonneg_left h2 hx0]
  · push Not at hsmall
    -- the logarithm of a large size
    have hlx : lg / 2 ≤ Real.logb 2 (x + 2) := by
      have h1 : lg ≤ Real.logb 2 (4 * (x + 2)) :=
        Real.logb_le_logb_of_le (by norm_num) hn0 (by linarith)
      rw [Real.logb_mul (by norm_num) (by linarith),
        show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
        at h1
      push_cast at h1
      linarith
    -- the query bound
    have hQB : x ≤ (K : ℝ) * n * lg := by
      have hM : L * (n + 1) ≤ 2 * (L + 1) * n := by nlinarith
      have hb := nlogBudget_monotone hM
      have hM0 : (0 : ℝ) < ((2 * (L + 1) * n : ℕ) : ℝ) := by
        have : 0 < 2 * (L + 1) * n := by positivity
        exact_mod_cast this
      have hbM : (nlogBudget (2 * (L + 1) * n) : ℝ) ≤ ((2 * (L + 1) * n : ℕ) : ℝ) * (2 * lg) := by
        unfold nlogBudget
        push_cast
        have hlog := Real.natLog_le_logb (2 * (L + 1) * n) 2
        push_cast at hlog
        have hsplit : Real.logb 2 (2 * ((L : ℝ) + 1) * n) ≤ 2 * lg := by
          rw [Real.logb_mul (by positivity) hn0.ne']
          have : Real.logb 2 (2 * ((L : ℝ) + 1)) ≤ lg := Real.logb_le_logb_of_le (by norm_num)
            (by positivity) (by exact_mod_cast hnL)
          linarith
        have hpos : (0 : ℝ) ≤ 2 * ((L : ℝ) + 1) * n := by positivity
        calc 2 * ((L : ℝ) + 1) * n * (Nat.log 2 (2 * (L + 1) * n) : ℝ)
            ≤ 2 * ((L : ℝ) + 1) * n * Real.logb 2 (2 * ((L : ℝ) + 1) * n) :=
              mul_le_mul_of_nonneg_left hlog hpos
          _ ≤ 2 * ((L : ℝ) + 1) * n * (2 * lg) := mul_le_mul_of_nonneg_left hsplit hpos
      have hμ' : x ≤ ((queryBound nlogBudget L A₀ n : ℕ) : ℝ) := by rw [hx]; exact_mod_cast hμ
      have hbr : (nlogBudget (L * (n + 1)) : ℝ) ≤ (nlogBudget (2 * (L + 1) * n) : ℝ) := by
        exact_mod_cast hb
      simp only [queryBound] at hμ'
      push_cast at hμ' hbM
      rw [hK]; push_cast
      have hA0 : (0 : ℝ) ≤ A₀ := Nat.cast_nonneg _
      have hlg1 : (1 : ℝ) ≤ lg := by linarith
      have hn1 : (n : ℝ) + 1 ≤ 2 * n * lg := by nlinarith
      have hinner : (n : ℝ) + 1 + nlogBudget (L * (n + 1)) ≤ (4 * L + 6) * n * lg := by
        nlinarith
      calc x ≤ A₀ * ((n : ℝ) + 1 + nlogBudget (L * (n + 1))) := hμ'
        _ ≤ A₀ * ((4 * L + 6) * n * lg) := mul_le_mul_of_nonneg_left hinner hA0
        _ = A₀ * (4 * L + 6) * n * lg := by ring
    have hlg0 : 0 < lg := by linarith
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    rw [div_le_iff₀ hden0]
    have hAK : (8 * (K : ℝ)) ≤ ((8 * K + 1 : ℕ) : ℝ) := by push_cast; linarith
    calc x ≤ (K : ℝ) * n * lg := hQB
      _ = (n : ℝ) / 4 * (8 * K) * (lg / 2) := by ring
      _ ≤ (n : ℝ) / 4 * ((8 * K + 1 : ℕ) : ℝ) * Real.logb 2 (x + 2) := by
          gcongr
      _ = (n : ℝ) / 4 * (((8 * K + 1 : ℕ) : ℝ) * Real.logb 2 (x + 2)) := by ring

/-- Tseitin's reduction from CircuitSAT to 3-SAT, with `numVars + length ≤ 25 · size + 25`
(as in SHWinWin's (a)). -/
theorem exists_tseitin : ∃ red : (Σ n, Circuit signature n 1) → Logic.PL.CNF ℕ,
    ComputableInPolyTime red (Boolean.encCircuit 1) encCNF ∧
    (∀ c, c ∈ CircuitSAT ↔ red c ∈ KSAT 3) ∧
    ∀ c, (red c).numVars + (red c).length ≤ 25 * c.2.size + 25 := by
  have hfan : ∀ c : Σ n, Circuit signature n 1, c.2.FanInAtMost 2 := fun c =>
    Program.fanInAtMost_iff.mpr fun j => by
      cases (c.2.program.lines j).op with
      | const b => cases b <;> decide
      | _ => decide
  let red : (Σ n, Circuit signature n 1) → Logic.PL.CNF ℕ :=
    fun c => Frontier.Compiler.toSatCNF c.2 Boolean.interpretation
  have hred : ComputableInPolyTime red (Boolean.encCircuit 1) encCNF :=
    CircuitCounting.computableInPolyTime_toSatCNF (σ := Boolean.signature) Boolean.encOp
      Boolean.interpretation
  have hmem : ∀ c, c ∈ CircuitSAT ↔ red c ∈ KSAT 3 := fun ⟨n, c⟩ => by
    simp only [red, KSAT, Set.mem_ofPred_eq, Frontier.Compiler.satisfiable_toSatCNF_iff]
    exact ⟨fun hc => ⟨fun cl hcl =>
        Frontier.Compiler.length_le_of_mem_toCNF Boolean.interpretation _ (hfan ⟨n, c⟩) hcl, hc⟩,
      fun hc => hc.2⟩
  refine ⟨red, hred, hmem, fun c => ?_⟩
  have hv := Frontier.Compiler.numVars_toCNF_le Boolean.interpretation (fun _ b => b) (hfan c)
  have hl := Frontier.Compiler.length_toCNF_le_numVars Boolean.interpretation (fun _ b => b)
    (hfan c)
  change (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).numVars ≤ _ at hv
  change (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).numVars +
    (Frontier.Compiler.toCNF c.2 Boolean.interpretation (fun _ b => b)).length ≤ _
  norm_num at hv hl
  omega

/-- **Transfer through Tseitin.** A 3-SAT decider with time `2 ^ G₃(μ)` times a polynomial, with
`G₃ ≥ 0`, gives a total CircuitSAT decider with exponent `max_{μ ≤ 25 s + 25} G₃ μ`. -/
theorem totalDecider_of_KSAT_time {G₃ : ℕ → ℝ} (hG₃ : ∀ μ, 0 ≤ G₃ μ) {e : ℕ}
    (hT : DecidableInTimeO (KSAT 3) encCNF fun φ =>
      (2 : ℝ) ^ G₃ (φ.numVars + φ.length) * (((encCNF φ).length : ℝ) + 1) ^ e) :
    TotalDecider (fun s =>
      (Finset.range (25 * s + 26)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ G₃) := by
  obtain ⟨red, hred, hmem, hsz⟩ := exists_tseitin
  obtain ⟨g₃, hg₃A, hg₃T⟩ := decidableInTimeO_iff_exists_computableInTimeO.mp hT
  obtain ⟨u, k, hu, hut⟩ := hg₃T.exists_computableInO
  obtain ⟨d, e₀, hdeg⟩ := hred.exists_degree
  obtain ⟨c₁, hc₁⟩ := hdeg.2
  have hcomp := ComputableInO.comp' hu hdeg.inO
  refine ⟨fun c => g₃ (red c), _, _, 1 + k * (c₁ + 1) ^ e + k, d + e₀ * e, hcomp,
    fun c => ((hmem c).trans (hg₃A (red c))).symm, fun c => ?_⟩
  set s := c.2.size
  set Lc : ℝ := ((Boolean.encCircuit 1 c).length : ℝ) + 1 with hLc
  have hLc1 : (1 : ℝ) ≤ Lc := by simp [Lc]
  set G := (Finset.range (25 * s + 26)).sup' ⟨0, Finset.mem_range.2 (by omega)⟩ G₃ with hG
  set Y : ℝ := (2 : ℝ) ^ G with hY
  have hG0 : 0 ≤ G := (hG₃ 0).trans (Finset.le_sup' G₃ (Finset.mem_range.2 (by omega)))
  have hY1 : 1 ≤ Y := Real.one_le_rpow (by norm_num) hG0
  set X : ℝ := Lc ^ (d + e₀ * e) with hX
  have hX1 : 1 ≤ X := one_le_pow₀ hLc1
  -- the 3-SAT exponent is at most the circuit exponent
  have hμ : (red c).numVars + (red c).length < 25 * s + 26 := by have := hsz c; omega
  have hG3 : G₃ ((red c).numVars + (red c).length) ≤ G :=
    Finset.le_sup' G₃ (Finset.mem_range.2 hμ)
  have h2 : (2 : ℝ) ^ G₃ ((red c).numVars + (red c).length) ≤ Y :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hG3
  -- the length of the reduced formula
  have hlen : ((encCNF (red c)).length : ℝ) + 1 ≤ ((c₁ : ℝ) + 1) * Lc ^ e₀ := by
    have h1 : ((encCNF (red c)).length : ℝ) ≤ c₁ * Lc ^ e₀ := by
      have := hc₁ c
      have : ((encCNF (red c)).length : ℝ) ≤ ((c₁ * ((Boolean.encCircuit 1 c).length + 1) ^ e₀ : ℕ) : ℝ) := by
        exact_mod_cast this
      simpa [Lc] using this
    have : (1 : ℝ) ≤ Lc ^ e₀ := one_le_pow₀ hLc1
    nlinarith
  have hP2 : (((encCNF (red c)).length : ℝ) + 1) ^ e ≤ ((c₁ : ℝ) + 1) ^ e * X := by
    calc (((encCNF (red c)).length : ℝ) + 1) ^ e ≤ (((c₁ : ℝ) + 1) * Lc ^ e₀) ^ e :=
          pow_le_pow_left₀ (by positivity) hlen e
      _ = ((c₁ : ℝ) + 1) ^ e * Lc ^ (e₀ * e) := by rw [mul_pow, ← pow_mul]
      _ ≤ ((c₁ : ℝ) + 1) ^ e * X :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hLc1 (by omega)) (by positivity)
  have hP1 : Lc ^ d ≤ X := pow_le_pow_right₀ hLc1 (by omega)
  have hu' : (u (red c) : ℝ) ≤ k * (Y * (((c₁ : ℝ) + 1) ^ e * X)) + k := by
    refine (hut (red c)).trans ?_
    have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
    gcongr
  have hk : (0 : ℝ) ≤ k := Nat.cast_nonneg _
  have hc1e : (0 : ℝ) ≤ ((c₁ : ℝ) + 1) ^ e := by positivity
  have hYX : X ≤ Y * X := le_mul_of_one_le_left (by linarith) hY1
  push_cast
  rw [← hLc]
  have hYX0 : 0 ≤ Y * X := by positivity
  nlinarith [mul_nonneg hk (mul_nonneg hc1e hYX0)]

/-- **(N), CircuitSAT form.** If for every `A > 0` CircuitSAT is decidable in time
`2 ^ (size / (A log₂ (size + 2)))` times a polynomial, some `E^NP` language is outside
`SIZE (C · n ⌊log₂ n⌋ + C)` for every `C`. -/
theorem exists_mem_ENP_not_mem_SIZE_nlog_of_circuitSAT
    (h : ∀ A : ℕ, 0 < A → ∃ e : ℕ, DecidableInTimeO CircuitSAT (Boolean.encCircuit 1)
      fun c => nlogTime A e c.2.size (Boolean.encCircuit 1 c).length) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * (n * Nat.log 2 n) + C) := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  refine ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP, fun C => ?_⟩
  obtain ⟨A, hA, hev⟩ := savings_nlog (R.lin + 2) (R.lin + 3 * C + 23)
  obtain ⟨e, hT⟩ := h A hA
  obtain ⟨g, t, c, hg, hAg, ht⟩ := hT.exists_computableInO
  have hdec : TotalDecider (fun s => (s : ℝ) / (A * Real.logb 2 ((s : ℝ) + 2))) :=
    ⟨g, t, t, c, e, hg, fun x => (hAg x).symm, fun x => ht x⟩
  exact witnessLanguage_not_mem_SIZE_of_budget R hHnot hdec nlogBudget_polyTime
    nlogBudget_monotone nlogBudget_polynomiallyBounded C hev

/-- **(N), 3-SAT form**, with `μ = numVars + length` as in `SH_iff_KSAT`. -/
theorem exists_mem_ENP_not_mem_SIZE_nlog_of_KSAT
    (h : ∀ A : ℕ, 0 < A → ∃ e : ℕ, DecidableInTimeO (KSAT 3) encCNF
      fun φ => nlogTime A e (φ.numVars + φ.length) (encCNF φ).length) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * (n * Nat.log 2 n) + C) := by
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  refine ⟨R.witnessLanguage, R.witnessLanguage_mem_ENP, fun C => ?_⟩
  obtain ⟨A, hA, hev⟩ := savings_nlog (R.lin + 2) (50 * (R.lin + 3 * C + 23) + 25)
  obtain ⟨e, hT⟩ := h A hA
  have hG₃ : ∀ μ : ℕ, 0 ≤ (μ : ℝ) / (A * Real.logb 2 ((μ : ℝ) + 2)) := fun μ =>
    div_nonneg (Nat.cast_nonneg _) (mul_nonneg (Nat.cast_nonneg _)
      (Real.logb_nonneg (by norm_num) (by linarith [(Nat.cast_nonneg μ : (0 : ℝ) ≤ μ)])))
  have hdec := totalDecider_of_KSAT_time
    (G₃ := fun μ : ℕ => (μ : ℝ) / (A * Real.logb 2 ((μ : ℝ) + 2))) hG₃ (e := e) hT
  refine witnessLanguage_not_mem_SIZE_of_budget R hHnot hdec nlogBudget_polyTime
    nlogBudget_monotone nlogBudget_polynomiallyBounded C ?_
  filter_upwards [hev] with n hn s hs
  refine Finset.sup'_le _ _ fun μ hμ => hn μ ?_
  have hμ' : μ ≤ 25 * s + 25 := Nat.lt_succ_iff.1 (Finset.mem_range.1 hμ)
  unfold queryBound at hs ⊢
  have hX : 1 ≤ n + 1 + nlogBudget ((R.lin + 2) * (n + 1)) := by omega
  nlinarith

/-- **The `n log n` win-win.** Either 3-SAT has no `2 ^ (μ / (A log₂ (μ + 2)))` algorithm for some
`A > 0`, or `E^NP ⊄ SIZE (O (n log n))`. -/
theorem KSAT_nlog_or_ENP_nlog :
    (∃ A : ℕ, 0 < A ∧ ∀ e : ℕ, ¬ DecidableInTimeO (KSAT 3) encCNF
      fun φ => nlogTime A e (φ.numVars + φ.length) (encCNF φ).length) ∨
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * (n * Nat.log 2 n) + C) := by
  by_cases h : ∀ A : ℕ, 0 < A → ∃ e : ℕ, DecidableInTimeO (KSAT 3) encCNF
      fun φ => nlogTime A e (φ.numVars + φ.length) (encCNF φ).length
  · exact Or.inr (exists_mem_ENP_not_mem_SIZE_nlog_of_KSAT h)
  · push Not at h
    exact Or.inl h

/-! ### Sanity: SHWinWin's (d) from (P) -/

/-- `SHWinWin.exists_mem_ENP_not_mem_SIZE_pow_of_not_SH`, re-derived from (L). -/
theorem exists_mem_ENP_not_mem_SIZE_pow_of_not_SH' (h : ¬ SH) :
    ∃ j : ℕ, 1 ≤ j ∧ ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * SHWinWin.budget j n + C) := by
  obtain ⟨p, hp0, hp1, sat, TS, SS, c0, e, hsatO, hspec, hTS⟩ := SHWinWin.exists_totalDecider_pow h
  have hdec : TotalDecider (fun s => (c0 : ℝ) * ((s : ℝ) + 1) ^ p) :=
    ⟨sat, TS, SS, c0, e, hsatO, hspec, hTS⟩
  obtain ⟨j, hj1, hjp⟩ : ∃ j : ℕ, 1 ≤ j ∧ (1 + 1 / (j : ℝ)) * p < 1 := by
    refine ⟨⌊p / (1 - p)⌋₊ + 1, by omega, ?_⟩
    have h1p : 0 < 1 - p := by linarith
    have hlt : p / (1 - p) < ((⌊p / (1 - p)⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact Nat.lt_floor_add_one _
    set J : ℝ := ((⌊p / (1 - p)⌋₊ + 1 : ℕ) : ℝ)
    have hJ : 0 < J := lt_of_le_of_lt (div_nonneg hp0.le h1p.le) hlt
    rw [div_lt_iff₀ h1p] at hlt
    have : p / J < 1 - p := by rw [div_lt_iff₀ hJ]; linarith
    have : (1 + 1 / J) * p = p + p / J := by ring
    linarith
  obtain ⟨k, hss⟩ := exists_NTIME_two_pow_div_pow_ssubset
  obtain ⟨H, hH, hHnot⟩ := Set.exists_of_ssubset hss
  obtain ⟨R⟩ := nonempty_linearReduction hH
  refine ⟨j, hj1, R.witnessLanguage, R.witnessLanguage_mem_ENP, fun C => ?_⟩
  have hj0 : j ≠ 0 := by omega
  have hmono : Monotone (SHWinWin.budget j) := fun a b hab =>
    Nat.mul_le_mul hab (nthRoot_monotone hj0 hab)
  have hpoly : PolynomiallyBounded (SHWinWin.budget j) := by
    refine polynomiallyBounded_iff_le.2 ⟨1, 2, fun n => ?_⟩
    have hr : Nat.nthRoot j n ≤ n :=
      (Nat.le_self_pow hj0 _).trans (Nat.pow_nthRoot_le (Or.inl hj0))
    unfold SHWinWin.budget
    nlinarith
  have hbb : ∀ m, (SHWinWin.budget j m : ℝ) ≤ m * (m : ℝ) ^ (1 / (j : ℝ)) := fun m => by
    unfold SHWinWin.budget
    push_cast
    exact mul_le_mul_of_nonneg_left (cast_nthRoot_le_rpow hj0 m) (Nat.cast_nonneg _)
  exact witnessLanguage_not_mem_SIZE_of_budget R hHnot hdec (SHWinWin.budget_polyTime j) hmono
    hpoly C (savings_of_rpow hp0.le (by positivity) hjp hbb c0 _ _)

end BudgetWilliams

#print axioms BudgetWilliams.KSAT_nlog_or_ENP_nlog
#print axioms BudgetWilliams.exists_mem_ENP_not_mem_SIZE_rootBudget_of_not_SH
#print axioms BudgetWilliams.exists_mem_ENP_forall_budget
#print axioms BudgetWilliams.exists_mem_ENP_not_mem_SIZE_pow_of_not_SH'
