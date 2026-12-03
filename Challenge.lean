module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Prime.Basic

@[expose] public section

namespace Mathoverflow371011

/-- The finite set of prime numbers `p` satisfying `p ≤ y`. -/
noncomputable def primesUpTo (y : ℝ) : Finset ℕ :=
  (Finset.Icc 2 ⌊y⌋₊).filter Nat.Prime

/-- The outcome space `{0, 1}^{P(y) × {1, ..., κ}}` of prime congruence indicators
for primes `p ≤ y` and `κ` integer shifts. -/
abbrev SieveOutcome (y : ℝ) (κ : ℕ) : Type :=
  primesUpTo y → Fin κ → Bool

/-- The congruence-indicator profile `(X'_{p, i}(n))_{p ≤ y, i < κ}` of a natural number
`n`, taking value `true` when `n ≡ a i (mod p)` and `false` otherwise. -/
noncomputable def empiricalProfile (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) (n : ℕ) :
    SieveOutcome y κ :=
  fun p i => if (p.1 : ℤ) ∣ (n : ℤ) - a i then true else false

/-- The empirical probability mass function of `(X'_{p, i}(n))_{p ≤ y, i < κ}` when `n`
is drawn uniformly from `{1, ..., ⌊x⌋₊}`. -/
noncomputable def empiricalLaw (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (σ : SieveOutcome y κ) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => empiricalProfile y a n = σ)).card : ℝ) /
    (⌊x⌋₊ : ℝ)

/-- The local congruence-indicator profile `(1_{m ≡ a i (mod p)})_{i < κ}` of a residue
representative `m` modulo `p`. -/
def localProfile (p : ℕ) {κ : ℕ} (a : Fin κ → ℤ) (m : ℕ) : Fin κ → Bool :=
  fun i => if (p : ℤ) ∣ (m : ℤ) - a i then true else false

/-- The higher-dimensional Kubilius product model on `SieveOutcome y κ`: coordinates at
distinct primes `p ≤ y` are mutually independent, with marginal at `p` induced by a
uniformly random residue `m ∈ {0, ..., p - 1}` modulo `p`. -/
noncomputable def kubiliusLaw (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (σ : SieveOutcome y κ) : ℝ :=
  ∏ p : primesUpTo y,
    (((Finset.range p.1).filter (fun m => localProfile p.1 a m = σ p)).card : ℝ) /
      (p.1 : ℝ)

/-- Total variation distance `(1 / 2) ∑_σ |P(σ) - Q(σ)|` between the empirical
congruence-indicator distribution and the higher-dimensional Kubilius model. -/
noncomputable def kubiliusTV (x y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : SieveOutcome y κ, |empiricalLaw x y a σ - kubiliusLaw y a σ|

/-- A general `κ`-dimensional local residue-partition model over primes `p ≤ y`: at each
prime `p`, a finite label type `Label p` with distinguished unsifted label `zero p` and
a `p`-periodic map `classify p : ℕ → Label p` having at most `κ` active residues in
`{0, ..., p - 1}`. This encompasses shift models, polynomial congruence tuples, and
arbitrary bounded-cardinality modular avoidance families including ramified or full
small primes `p ≤ κ`. -/
structure LocalSieveModel (y : ℝ) (κ : ℕ) where
  /-- Local label alphabet at modulus `p`. -/
  Label : ℕ → Type
  /-- Finiteness of each local label alphabet. -/
  instFintype : ∀ p, Fintype (Label p)
  /-- Decidable equality on each local label alphabet. -/
  instDecEq : ∀ p, DecidableEq (Label p)
  /-- Distinguished unsifted label at modulus `p`. -/
  zero : ∀ p, Label p
  /-- Local residue classification map at modulus `p`. -/
  classify : ∀ p, ℕ → Label p
  /-- Periodicity of `classify p` modulo `p` for every `p ∈ primesUpTo y`. -/
  periodic : ∀ p ∈ primesUpTo y, ∀ n : ℕ, classify p n = classify p (n % p)
  /-- Sieve-dimension condition: at most `κ` residues mod `p` are active. -/
  active_card_le : ∀ p ∈ primesUpTo y,
    ((Finset.range p).filter (fun m => classify p m ≠ zero p)).card ≤ κ

attribute [instance] LocalSieveModel.instFintype LocalSieveModel.instDecEq

/-- Outcome space of a general `LocalSieveModel y κ`. -/
abbrev LocalSieveModel.Outcome {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) : Type :=
  ∀ p : primesUpTo y, M.Label p.1

/-- Empirical residue-label profile of `n` under `M`. -/
def LocalSieveModel.profile {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ) (n : ℕ) :
    M.Outcome :=
  fun p => M.classify p.1 n

/-- Empirical law of `M.profile n` for `n` uniform on `{1, ..., ⌊x⌋₊}`. -/
noncomputable def LocalSieveModel.empLaw {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (x : ℝ) (σ : M.Outcome) : ℝ :=
  (((Finset.Icc 1 ⌊x⌋₊).filter (fun n => M.profile n = σ)).card : ℝ) / (⌊x⌋₊ : ℝ)

/-- Product Kubilius model law of `M` across `p ∈ primesUpTo y`. -/
noncomputable def LocalSieveModel.modLaw {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (σ : M.Outcome) : ℝ :=
  ∏ p : primesUpTo y,
    (((Finset.range p.1).filter (fun m => M.classify p.1 m = σ p)).card : ℝ) /
      (p.1 : ℝ)

/-- Total variation distance between `M.empLaw x` and `M.modLaw`. -/
noncomputable def LocalSieveModel.sieveTV {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (x : ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ σ : M.Outcome, |M.empLaw x σ - M.modLaw σ|


theorem kubiliusTV_eq_sup_event {x : ℝ} (hx : 1 ≤ x) (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ) :
    (∀ E : Finset (SieveOutcome y κ),
      |∑ σ ∈ E, empiricalLaw x y a σ - ∑ σ ∈ E, kubiliusLaw y a σ| ≤
        kubiliusTV x y a) ∧
    (∃ E : Finset (SieveOutcome y κ),
      |∑ σ ∈ E, empiricalLaw x y a σ - ∑ σ ∈ E, kubiliusLaw y a σ| =
        kubiliusTV x y a) := sorry

theorem kubiliusLaw_marginal (y : ℝ) {κ : ℕ} (a : Fin κ → ℤ)
    (p : primesUpTo y) (i : Fin κ) :
    ∑ σ ∈ Finset.univ.filter (fun σ : SieveOutcome y κ => σ p i = true),
      kubiliusLaw y a σ = 1 / (p.1 : ℝ) := sorry

theorem LocalSieveModel.sieveTV_le_explicit {y : ℝ} {κ : ℕ} (M : LocalSieveModel y κ)
    (hκ : 1 ≤ κ) {x : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hu : (12000 : ℝ) ≤ Real.log x / ((κ : ℝ) * Real.log y)) :
    M.sieveTV x ≤
      5 * (Real.log x / ((κ : ℝ) * Real.log y * 11000)) ^
        (-(Real.log x / Real.log y) / 10) +
      x ^ (-(1 / 4 : ℝ)) := sorry

theorem kubiliusTV_le_explicit {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hu : (12000 : ℝ) ≤ Real.log x / ((κ : ℝ) * Real.log y)) :
    kubiliusTV x y a ≤
      5 * (Real.log x / ((κ : ℝ) * Real.log y * 11000)) ^
        (-(Real.log x / Real.log y) / 10) +
      x ^ (-(1 / 4 : ℝ)) := sorry

theorem LocalSieveModel.sieveTV_le_tenenbaum_uniform {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (y : ℝ) (M : LocalSieveModel y κ) (x : ℝ),
        2 ≤ y → y ≤ x →
        A ≤ Real.log x / ((κ : ℝ) * Real.log y) →
        M.sieveTV x ≤
          (Real.log x / ((κ : ℝ) * Real.log y * A)) ^
            (-(1 - ε) * (Real.log x / Real.log y)) +
          x ^ (-1 + ε) := sorry

theorem kubiliusTV_le_tenenbaum_uniform {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        A ≤ Real.log x / ((κ : ℝ) * Real.log y) →
        kubiliusTV x y a ≤
          (Real.log x / ((κ : ℝ) * Real.log y * A)) ^
            (-(1 - ε) * (Real.log x / Real.log y)) +
          x ^ (-1 + ε) := sorry

theorem kubiliusTV_le_exp_uKappa {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    kubiliusTV x y a ≤
      Real.exp 3300 * Real.exp (-(Real.log x / ((κ : ℝ) * Real.log y)) / 10) := sorry

theorem kubiliusTV_le_exp_kappa_mul_exp_u {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x) :
    kubiliusTV x y a ≤
      Real.exp (3300 * (κ : ℝ)) *
        (Real.exp (-(Real.log x / Real.log y) / 10) + x ^ (-(1 / 10 : ℝ))) := sorry

theorem kubiliusTV_le_superexp_uKappa :
    ∃ C : ℝ, 0 < C ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / ((κ : ℝ) * Real.log y)) ^
              (-(1 / 20 : ℝ) * (Real.log x / ((κ : ℝ) * Real.log y))) +
            x ^ (-(1 / 20 : ℝ))) := sorry

theorem kubiliusTV_le_fixed_kappa_tenenbaum {κ : ℕ} (hκ : 1 ≤ κ)
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ C : ℝ, 0 < C ∧
      ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / Real.log y) ^
              (-(1 - ε) * (Real.log x / Real.log y)) +
            x ^ (-1 + ε)) := sorry

theorem mathoverflow_371011 :
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * Real.exp (-c * (Real.log x / ((κ : ℝ) * Real.log y)))) ∧
    (∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * ((Real.log x / ((κ : ℝ) * Real.log y)) ^
              (-c * (Real.log x / ((κ : ℝ) * Real.log y))) +
            x ^ (-c))) ∧
    (∀ κ : ℕ, 1 ≤ κ → ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c))) := sorry

theorem kubiliusTV_ge_one_sub_subcritical {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    {κ : ℕ} (hκ : 1 ≤ κ) {x y : ℝ} (hy : 2 ≤ y) (hyx : y ≤ x)
    (hy1 : Real.exp (48 / η) ≤ y) (hy2 : (2 * (κ : ℝ)) ^ (4 / η) ≤ y)
    (hu : Real.log x / ((κ : ℝ) * Real.log y) ≤ 1 - η) :
    1 - 15 / (η ^ 2 * (κ : ℝ)) - y ^ (-(η * (κ : ℝ) / 4)) ≤
      kubiliusTV x y (fun i : Fin κ => (i.1 : ℤ)) := sorry

theorem exp_kappa_prefactor_sharp {Φ : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hΦ : ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
      kubiliusTV x y a ≤
        Φ κ * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c)))
    {κ : ℕ} (hκ : 120 ≤ κ) :
    (1 / 8 : ℝ) * Real.exp (c * (κ : ℝ) / 2) ≤ Φ κ := sorry

theorem not_uniform_exp_u :
    ¬ ∃ C c : ℝ, 0 < C ∧ 0 < c ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (a : Fin κ → ℤ) (x y : ℝ), 2 ≤ y → y ≤ x →
        kubiliusTV x y a ≤
          C * (Real.exp (-c * (Real.log x / Real.log y)) + x ^ (-c)) := sorry

theorem kubiliusTV_ge_tenenbaum_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ B : ℝ, 1 ≤ B ∧
      ∀ (κ : ℕ), 1 ≤ κ → ∀ (x y : ℝ), 2 ≤ y → y ≤ x →
        4 / ε ≤ Real.log x / ((κ : ℝ) * Real.log y) →
        (B * (κ : ℝ) * (Real.log x / ((κ : ℝ) * Real.log y))) ^ (8 / ε) ≤ y →
        (B * (Real.log x / ((κ : ℝ) * Real.log y))) ^
          (-(1 + ε) * (Real.log x / Real.log y)) ≤
        kubiliusTV x y (fun i : Fin κ => (i.1 : ℤ)) := sorry

theorem kubiliusTV_odd_ge_inv {κ : ℕ} (hκ : 1 ≤ κ) (a : Fin κ → ℤ)
    {m : ℕ} (hm : 1 ≤ m) {y : ℝ} (hy : 2 ≤ y) :
    1 / (2 * (2 * (m : ℝ) + 1)) ≤ kubiliusTV (2 * (m : ℝ) + 1) y a := sorry

end Mathoverflow371011
