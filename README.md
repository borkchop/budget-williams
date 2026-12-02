# Budget Williams

A Lean 4 proof (Lean v4.37.0-rc1, Mathlib v4.37.0-rc1) of Williams's algorithmic method for circuit
lower bounds with the size budget as a parameter, together with its power and `n log n`
instances.

## Headline theorems

```lean
theorem BudgetWilliams.KSAT_nlog_or_ENP_nlog :
    (∃ A : ℕ, 0 < A ∧ ∀ e : ℕ, ¬ DecidableInTimeO (KSAT 3) encCNF
      fun φ => nlogTime A e (φ.numVars + φ.length) (encCNF φ).length) ∨
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * (n * Nat.log 2 n) + C)
```

Either 3-SAT (clauses of width at most 3) cannot be solved in time 2^{μ/(A·log₂ μ)}·poly for some
A (μ = variables + clauses), or some E^NP language needs more than C·n⌊log₂ n⌋ + C gates at infinitely many lengths, for every C.
(Precisely, the time is `nlogTime A e μ len = 2 ^ (μ / (A · log₂ (μ + 2))) · (len + 1) ^ e`.)

```lean
theorem BudgetWilliams.exists_mem_ENP_not_mem_SIZE_nlog_of_KSAT
    (h : ∀ A : ℕ, 0 < A → ∃ e : ℕ, DecidableInTimeO (KSAT 3) encCNF
      fun φ => nlogTime A e (φ.numVars + φ.length) (encCNF φ).length) :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ C : ℕ, L ∉ SIZE (fun n => C * (n * Nat.log 2 n) + C)
```

If 3-SAT can be solved in time 2^{μ/(A·log₂ μ)}·poly for every A, then some E^NP language is
outside `SIZE(C·n⌊log₂ n⌋ + C)` for every C.

```lean
theorem BudgetWilliams.exists_mem_ENP_not_mem_SIZE_rootBudget_of_not_SH (h : ¬ SH) :
    ∃ p : ℝ, 0 < p ∧ p < 1 ∧
      DecidableInPowerExpTime (KSAT 3) encCNF (fun φ => φ.numVars + φ.length) p ∧
      ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
        ∀ a q : ℕ, 0 < q → (a / q : ℝ) < (1 - p) / p →
          ∀ C : ℕ, L ∉ SIZE (fun n => C * rootBudget a q n + C)
```

If SH fails, 3-SAT has a power saving p < 1, and one E^NP language is outside
`SIZE(C·n⌊n^{a/q}⌋ + C)` for every C and every rational a/q < (1 − p)/p
(`rootBudget a q n = n * Nat.nthRoot q (n ^ a)`).

```lean
theorem BudgetWilliams.exists_mem_ENP_forall_budget :
    ∃ L : Language Bool, (L : Set (List Bool)) ∈ ENP encBits ∧
      ∀ b : ℕ → ℕ, ComputableInPolyTime b encUnary encUnary → Monotone b →
        PolynomiallyBounded b → BudgetSaving b → ∀ C : ℕ, L ∉ SIZE (fun n => C * b n + C)
```

One E^NP language is outside `SIZE(C·b n + C)` for every C and every admissible budget b whose
circuit-satisfiability savings hold.

## The generic lemma

```lean
def TotalDecider (G : ℕ → ℝ) : Prop :=
  ∃ (sat : (Σ n, Circuit signature n 1) → Bool) (TS SS : (Σ n, Circuit signature n 1) → ℕ)
    (c e : ℕ), ComputableInO sat (Boolean.encCircuit 1) encBool TS SS ∧
    (∀ x, sat x = true ↔ x ∈ CircuitSAT) ∧
    ∀ x, (TS x : ℝ) ≤ c * (2 ^ G x.2.size * (((Boolean.encCircuit 1 x).length : ℝ) + 1) ^ e) + c

def queryBound (b : ℕ → ℕ) (L A n : ℕ) : ℕ := A * (n + 1 + b (L * (n + 1)))

theorem BudgetWilliams.witnessLanguage_not_mem_SIZE_of_budget {H : Set (List Bool)}
    (R : LinearReduction H) {k : ℕ} (hHnot : H ∉ NTIME encBits (fun n => 2 ^ n / (n + 1) ^ k))
    {G : ℕ → ℝ} (hdec : TotalDecider G)
    {b : ℕ → ℕ} (hb : ComputableInPolyTime b encUnary encUnary) (hbmono : Monotone b)
    (hbpoly : PolynomiallyBounded b) (C : ℕ)
    (hG : ∀ᶠ n : ℕ in atTop,
      ∀ s ≤ queryBound b (R.lin + 2) (R.lin + 3 * C + 23) n, G s ≤ (n : ℝ) / 4) :
    (R.witnessLanguage : Language Bool) ∉ SIZE (fun n => C * b n + C)
```

The hypotheses are as follows:

* **The budget `b`:** monotone, polynomially bounded and computable in polynomial time on unary
  numbers.
* **The CircuitSAT decider:** total, with running time `2 ^ G(size)` times a polynomial in the
  encoding length.
* **Savings:** eventually, `G` is at most `n / 4` on every circuit size up to the query bound
  `A · (n + 1 + b (L · (n + 1)))`, which bounds the checker circuits built from a guessed
  circuit of size `C · b + C`.

`G` need not be monotone. `BudgetSaving b` asks for such a decider for every pair of
constants `L` and `A`.

## Read precisely

* `SIZE` counts gates only, so it is Arora–Barak's `SIZE` up to the inputs. The gates are fan-in-2
  De Morgan gates ([definition](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Circuit/Boolean/PPoly.lean#L60-L65)).
* Each bound holds infinitely often, not almost everywhere. `L ∉ SIZE s` means one length is too
  hard, and the additive `C` makes it infinitely many.
* `SH` ([definition](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/FineGrained/SatisfiabilityHypothesis.lean#L50-L56)),
  `ENP` ([definition](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/Classes/Oracle/Exponential.lean#L126-L129)),
  `SIZE`, `DecidableInTimeO` and `KSAT` are cslib-frontier's own definitions at
  `7e486c6`, imported unchanged.
* "One language for all budgets" holds because the witness language depends only on the fixed
  reduction `R` of a fixed hard language `H`. It is chosen before the budget, the exponent, the
  decider and `C`.

## Relation to existing results

cslib-frontier's linear bound
([`exists_mem_ENP_forall_not_mem_SIZE_linear`](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/Classes/AlgorithmsToLowerBounds/ENPLinearSize.lean#L79),
Corollary C.1 of OpenAI's manuscript) and its `n √log n` bound
([`exists_mem_ENP_frequently_lt_circuitComplexity`](https://github.com/cslib-community/cslib-frontier/blob/7e486c648c6c349b477c21d07cbf0c724153eb32/CslibFrontier/Computability/Complexity/Classes/AlgorithmsToLowerBounds/Quantitative.lean#L184),
OpenAI's Corollary 1.4) are hard-wired instances of the same argument. This lemma makes the
budget a parameter. Both of these rest on OpenAI's ETH-refutation manuscript, which is not yet
peer-reviewed: C.1 through `CountingNativeEndpoint.decidableInSubexpTime_KSAT`, and the `n √log n`
bound through the contraction-counting algorithm of the manuscript's Theorem 1.1. The results in
this repository do not use either.

The `n log n` target is Open Problem 1 of [arXiv:2611.07972](https://arxiv.org/abs/2611.07972):
"Is there a language in E^{NP} that requires Boolean circuits of size Ω(n log n)?" This repository
proves only the conditional, either/or form. The paper's model (full binary basis) also differs
from cslib's De Morgan `SIZE`.

## Prior work

* R. Williams, *Improving Exhaustive Search Implies Superpolynomial Lower Bounds* (STOC 2010),
  Theorem 6.1.
* H. Jahanjou, E. Miles and E. Viola, *Local Reductions* (ICALP 2015, LNCS 9134;
  [arXiv:1311.3171](https://arxiv.org/abs/1311.3171)), Corollaries 2–3: the linear-size and ETH/SETH
  forms of the tradeoff. They do not state the `n log n` / `2^{o(s/log s)}` form; that instance
  follows the same proof.
* Samuel Schlesinger's unmerged October 31 "M0" generic design in
  [cslib-frontier#1539](https://github.com/cslib-community/cslib-frontier/issues/1539). This
  repository is close to that design.
* The linear Corollary C.1 in cslib-frontier (`exists_mem_ENP_forall_not_mem_SIZE_linear`).
* Related, but a different method (hardness magnification, and a conclusion about NP rather than
  E^NP): L. Chen, C. Jin and R. Williams, *Hardness Magnification for all Sparse NP Languages*
  (FOCS 2019), Theorem 1.4: if some 2^{n^ε}-sparse NP language is not computable in Õ(n) time with
  Õ(n^ε) advice, then NP ⊄ SIZE(n·log^c n) for all c ≥ 1.

These are routine instances of the algorithmic method, not new theorems on paper. To our
knowledge, this is the first machine-checked generic-budget version, and the first machine-checked
statement of the `n log n` either/or.

## Axioms

`#print axioms` on `KSAT_nlog_or_ENP_nlog`, `exists_mem_ENP_not_mem_SIZE_nlog_of_KSAT`,
`exists_mem_ENP_not_mem_SIZE_rootBudget_of_not_SH` and `exists_mem_ENP_forall_budget` reports
`[propext, Classical.choice, Quot.sound]`.

## Build

```
lake exe cache get
lake build
```

## Credits

* Samuel Schlesinger and Olivia Daniels: `LinearSize.lean` in cslib-frontier, adapted for the
  generic lemma.
* Samuel Schlesinger: the "M0" generic-budget design (cslib-frontier#1539) and the `NthRoot` lemma.
* Erik Demaine and the cslib-frontier authors.
* The MIT Hardness Group: the Satisfiability Hypothesis, formalized in cslib-frontier as
  `SH_iff_KSAT` and `SH_iff_WeakETH`.
* R. Williams: the algorithmic method.
* OpenAI: the multitape Weak ETH definitions (via weak-eth-square).
* Anthropic: the Groundwork / PolyT toolkit (via weak-eth-bridge-palomar).

Written with AI assistance (Claude Code), with research support from Grok.

Related: [borkchop/sh-win-win](https://github.com/borkchop/sh-win-win),
[borkchop/weak-eth-square](https://github.com/borkchop/weak-eth-square),
[borkchop/weak-eth-bridge-palomar](https://github.com/borkchop/weak-eth-bridge-palomar),
[cslib-frontier#8457](https://github.com/cslib-community/cslib-frontier/issues/8457).

License: Apache-2.0 (see `LICENSE` and `NOTICE`).
