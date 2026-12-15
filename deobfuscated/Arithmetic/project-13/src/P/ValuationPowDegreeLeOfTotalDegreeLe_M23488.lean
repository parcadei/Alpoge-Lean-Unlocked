import P.VanishingOfOppositeLinearForms_M23309
import P.SharpInequalityAt_M24050
import P.AffineRelationSystem_M56484
import P.MemIffSupportWeightLe_M28137
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial NumberField IsDedekindDomain

abbrev IntegralFieldRealization (L : Type) [Field L] [NumberField L] := HeightOneSpectrum (𝓞 L)
section
variable {L : Type} [Field L] [NumberField L]
def valuation_pow_degree_le_of_total_degree_le (w : IntegralFieldRealization L) (y : L) : ℤ := -WithZero.log (w.valuation L y)
def Over (w : IntegralFieldRealization L) (q : ℕ) : Prop := q.Prime ∧ (q : 𝓞 L) ∈ w.asIdeal
def exists_invariant_of_bounded_degree (w : IntegralFieldRealization L) (q : ℕ) (y : L) : ℝ := (valuation_pow_degree_le_of_total_degree_le w y : ℝ) / (valuation_pow_degree_le_of_total_degree_le w (q : L) : ℝ)
def preserves_valuation_subring (w : IntegralFieldRealization L) (g : L ≃ₐ[ℚ] L) : Prop :=
  ∀ y : L, w.valuation L y ≤ 1 → w.valuation L (g y - y) < 1
def mem_and_fixed_by_compatible_automorphisms (w : IntegralFieldRealization L) (y : L) : Prop := ∀ g, preserves_valuation_subring w g → g y = y
end

def normalized_residue_map {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) : MvPolynomial (γ ⊕ ι) ℤ →+* S :=
  eval₂Hom (Int.castRingHom S) (Sum.elim (fun g => (c g : S)) x)
def residue_weighted_subobject {γ ι S : Type} [CommRing S] (c : γ → ℤ) (x : ι → S) (Θ : S)
    (a : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)) : S :=
  a.eval₂ (normalized_residue_map c x) Θ
def MonicPlaneModel {p : ℕ} {S : Type} (n : ℕ) (a b : WittVector p S) : Prop := ∀ j < n, a.coeff j = b.coeff j
def Bou_100 {σ : Type} (κ m : ℕ) (J : ℝ) (t : σ → ℚ) : Prop :=
  ∃ H : MvPolynomial σ ℤ, H ≠ 0 ∧ has_negligible_height κ m J H ∧ aeval t H = 0

structure NaturalScalarFamilyCondition (γ ι η ζ φ : Type) where
  D : MvPolynomial (γ ⊕ ι) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  y : φ → η → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  be : φ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  exists_rational_intertwiner_of_weight_vanishing : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  prime_ideal_matrix_lift : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  adjoint_conjugate_bracket_coordinates : φ → ζ → Polynomial (MvPolynomial (γ ⊕ ι) ℤ)
  ideal_multiplicity_le : φ → Bool
  inf : φ
  monic : W.Monic ∧ ∀ f i, (prime_ideal_matrix_lift f i).Monic
namespace NaturalScalarFamilyCondition
variable {γ σ ν η ζ φ : Type} (𝒜 : NaturalScalarFamilyCondition γ (σ ⊕ ν) η ζ φ) (c : γ → ℤ)
def PolynomialTraceRealization : Prop := ∀ (S : Type) [CommRing S] (x : σ ⊕ ν → S) (Θ : S), IsUnit (normalized_residue_map c x 𝒜.D) →
    residue_weighted_subobject c x Θ 𝒜.W = 0 →
  IsUnit (residue_weighted_subobject c x Θ (Polynomial.derivative 𝒜.W)) ∧ ∀ f i,
      residue_weighted_subobject c x (residue_weighted_subobject c x Θ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.prime_ideal_matrix_lift f i) = 0
def CommonFormallyEtaleHypersurfaceChart (p : ℕ) [Fact p.Prime] (n : ℕ) (f : φ) (Q₀ : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : σ => n)
    (R : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) fun _ : η ⊕ ζ => n) : Prop :=
  ∀ (S : Type) [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p (σ ⊕ ν) S) (Θ : WittVector p S)
      (Y : η → S)
    (Z : WittCoordinateLift p ζ S) (β : S), IsUnit ((normalized_residue_map c x 𝒜.D).coeff 0) → MonicPlaneModel n (residue_weighted_subobject c x Θ 𝒜.W) 0 →
    (∀ i, (normalized_residue_map c x 𝒜.D).coeff 0 * Y i = (residue_weighted_subobject c x Θ (𝒜.y f i)).coeff 0) →
    (∀ i, MonicPlaneModel n (normalized_residue_map c x 𝒜.D * Z i) (residue_weighted_subobject c x (residue_weighted_subobject c x Θ (𝒜.exists_rational_intertwiner_of_weight_vanishing f i)) (𝒜.adjoint_conjugate_bracket_coordinates f i))) →
    (normalized_residue_map c x 𝒜.D).coeff 0 * β = (residue_weighted_subobject c x Θ (𝒜.be f)).coeff 0 →
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ (fun l => x (.inl l)) Q₀ =
      β ^ p ^ (n - 1) * ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _
          (Sum.elim (fun i => WittVector.teichmuller p (Y i)) Z) R
variable {L : Type} [Field L] [NumberField L] (t : σ ⊕ ν → ℚ) (ϑ : L)
end NaturalScalarFamilyCondition
structure ProjectiveImageCriterion (γ : Type) (s : ℕ) (Φ B : Type) where
  dl : MvPolynomial (γ ⊕ Fin s) ℤ
  W : Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  el : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  mp : Φ → Polynomial (MvPolynomial (γ ⊕ Fin s) ℤ)
  inv : Φ → Φ
  fr : B → Fin s → Φ
  root : B
  par : B → B
  rk : B → ℕ
  pos : B → Fin s
  P : B → MvPolynomial (γ ⊕ Option (Fin s)) ℤ
  u : B → Φ
  u' : B → Φ
  normalized_coordinate_ratio : B → Φ
  monic : W.Monic ∧ ∀ f, (mp f).Monic
  algebraic_of_affine_coordinates : ∀ β, rk β ≤ s
  adjoin_bound_of_root : rk root = 0
  step : ∀ β ≠ root, rk (par β) < rk β ∧ ∀ i ≠ pos β, fr (par β) i = fr β i
namespace ProjectiveImageCriterion
variable {γ Φ B : Type} {s : ℕ} (𝓜 : ProjectiveImageCriterion γ s Φ B) (c : γ → ℤ)
def arg {S : Type} (v : Φ → S) (β : B) : Option (Fin s) → S :=
  fun o => o.elim (v (𝓜.fr (𝓜.par β) (𝓜.pos β))) fun i => v (𝓜.fr β i)
def PolynomialTraceRealization : Prop := ∀ (S : Type) [CommRing S] (T : Fin s → S) (Θ : S) (v : Φ → S),
    IsUnit (normalized_residue_map c T 𝓜.dl) →
  residue_weighted_subobject c T Θ 𝓜.W = 0 → (∀ f, normalized_residue_map c T 𝓜.dl * v f = residue_weighted_subobject c T Θ (𝓜.el f)) →
  IsUnit (residue_weighted_subobject c T Θ (Polynomial.derivative 𝓜.W)) ∧
  (∀ f, v f * v (𝓜.inv f) = 1 ∧ residue_weighted_subobject c T (residue_weighted_subobject c T Θ (𝓜.el f)) (𝓜.mp f) = 0) ∧
  (∀ i, v (𝓜.fr 𝓜.root i) = T i) ∧ v (𝓜.normalized_coordinate_ratio 𝓜.root) = ∏ i, T i ∧
  ∀ β ≠ 𝓜.root, normalized_residue_map c (𝓜.arg v β) (𝓜.P β) = 0 ∧
      v (𝓜.u β) * normalized_residue_map c (𝓜.arg v β) (pderiv (.inr none) (𝓜.P β)) = 1 ∧
    v (𝓜.u' β) * normalized_residue_map c (𝓜.arg v β) (pderiv (.inr (some (𝓜.pos β))) (𝓜.P β)) = 1 ∧
    v (𝓜.normalized_coordinate_ratio β) * v (𝓜.fr (𝓜.par β) (𝓜.pos β)) * v (𝓜.u' β) =
        -(v (𝓜.normalized_coordinate_ratio (𝓜.par β)) * v (𝓜.fr β (𝓜.pos β)) * v (𝓜.u β))
variable {L : Type} [Field L] [NumberField L]
def val (t : Fin s → ℚ) (ϑ : L) (f : Φ) : L :=
  residue_weighted_subobject c (fun i => (t i : L)) ϑ (𝓜.el f) / normalized_residue_map c (fun i => (t i : L)) 𝓜.dl
open Classical in
def exi_112 (t : Fin s → ℚ) (ϑ : L) (w : IntegralFieldRealization L) (β : B) : ℝ :=
  if ∀ i, w.valuation L (𝓜.val c t ϑ (𝓜.fr β i)) = 1 then 0 else 1
end ProjectiveImageCriterion
end w_arith.exists_symplectic_action_with_shift.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.Core
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial

theorem polynomial_atlas_estimate (p : ℕ) [Fact p.Prime] (K : Type) [Field K] {ι κ φ : Type} (n : ℕ)
    {k k' : ℕ} (hk : k ≤ k')
    {c : ℝ} (hc : 0 < c) (r : WittCoordinateLift p κ (Pol_101 K fun _ : ι => n)) (τ : ι → ℝ) (γ : ℕ → ℝ)
    (U : ℕ → φ → Pol_101 K fun _ : ι => n)
    (j : ℕ) : null p K n k r τ γ U j ≤ null p K n k' r (fun l => τ l / c)
        (fun j => γ j / c) U j := by
  have one : ∀ {ν : Type}, weight_filtration_1 p (fun _ : ν => n) K 1 k ≤ weight_filtration_1 p (fun _ : ν => n) K 1 k' := by
    intro ν Q h
    exact mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans (Nat.cast_le.2 hk)
  have div : ∀ x : ℝ, weight_filtration_1 p (fun _ : ι => n) K τ x ≤
      weight_filtration_1 p (fun _ : ι => n) K (fun l => τ l / c) (x / c) := by
    intro x Q h
    refine mem_iff_support_weight_le.2 fun a ha => ?_
    have e : finrank_adjoin_le_card_of_galois_labels p (fun l => τ l / c) a = finrank_adjoin_le_card_of_galois_labels p τ a / c := by
      simp only [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_apply, Finsupp.sum, Finset.sum_div, nsmul_eq_mul]
      exact Finset.sum_congr rfl fun v _ => by ring
    rw [e]
    exact div_le_div_of_nonneg_right (mem_iff_support_weight_le.1 h a ha) hc.le
  have rel : associated_submodule_2 p K n k r ≤ associated_submodule_2 p K n k' r := Submodule.map_mono (inf_le_inf_left _ one)
  induction j with
  | zero => exact le_rfl
  | succ j ih =>
    exact sup_le_sup ih (inf_le_inf (inf_le_inf one (div _))
      (iInf_mono fun f => mul_le_mul' (sup_le_sup (sup_le_sup_left rel _) ih) one))

end w_arith.exists_symplectic_action_with_shift.Core

end

end

section

open scoped BigOperators
noncomputable section
namespace w_arith.exists_symplectic_action_with_shift.cartier_image_condition
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.Core
section
variable (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ) {α β : Type}

abbrev AnalyticCoordinateData (ι : Type) : Type := Pol_101 K fun _ : ι => n
def witt_vector_mv_polynomial_eval {S : Type} [CommRing S] [Algebra K S] (x : α → WittVector p S) :
    MvPolynomial α (WittVector p K) →+* WittVector p S :=
        eval₂Hom (WittVector.map (algebraMap K S)) x
def pull {σ ι : Type} (e : σ → ι) : AnalyticCoordinateData K n σ →ₐ[K] AnalyticCoordinateData K n ι := ev K _ fun s => exists_universal_support_polynomial p _ K (e s)
variable (den : MvPolynomial α (WittVector p K)) (num : β → MvPolynomial α (WittVector p K))
def rel : WittCoordinateLift p β (AnalyticCoordinateData K n (α ⊕ β)) := fun l =>
  witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den * exists_universal_support_polynomial p _ K (.inr l) - witt_vector_mv_polynomial_eval p K
      (fun a => exists_universal_support_polynomial p _ K (.inl a)) (num l)
def sum_coordinate_data : AnalyticCoordinateData K n (α ⊕ β) := (witt_vector_mv_polynomial_eval p K (fun a => exists_universal_support_polynomial p _ K (.inl a)) den).coeff
    0 ^ p ^ (n - 1)
def flag_vanishing_condition (A : AnalyticCoordinateData K n (α ⊕ β)) : Prop :=
  ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (α ⊕ β) S),
  (witt_vector_mv_polynomial_eval p K (x ∘ .inl) den).coeff 0 ≠ 0 →
  (∀ l, witt_vector_mv_polynomial_eval p K (x ∘ .inl) den * x (.inr l) = witt_vector_mv_polynomial_eval p K (x ∘ .inl) (num l)) → ev K _ x A = 0
def wronskian_bounds_of_group_data {ι κ : Type} (t : ℝ) (k : ℕ) (r : WittCoordinateLift p κ (AnalyticCoordinateData K n ι)) : Submodule K (AnalyticCoordinateData K n ι) :=
  (weighted_polynomial_submodule_1 p (fun _ : κ => n) K 1 t ⊓ weight_filtration_1 p (fun _ : κ => n) K 1 k).map
      (ev K (fun _ : κ => n) r).toLinearMap

def finite_pair_condition [Fintype α] [Fintype β] : Prop :=
  ∀ c t : ℕ, 0 < n → 0 < t → den.totalDegree ≤ c → (∀ l, (num l).totalDegree ≤ c) →
  sum_coordinate_data p K n (β := β) den ≠ 0 → ∃ T : AnalyticCoordinateData K n (α ⊕ β) →ₗ[K] AnalyticCoordinateData K n (α ⊕ β),
    (∀ N A, T (pull p K n .inl N * A) = pull p K n .inl N * T A) ∧ T 1 =
        sum_coordinate_data p K n den ^ (n * t) ∧
    (∀ (τ : α ⊕ β → ℝ) (t₀ γ : ℝ) A, 0 ≤ t₀ → (∀ l, 0 ≤ τ l ∧ τ l ≤ t₀) → A ∈ weight_filtration_1 p _ K τ γ →
      T A ∈ weight_filtration_1 p _ K τ (γ + t₀ * ((n * c + c + 1) * t : ℕ))) ∧
    ∀ (b : ℕ) A, t ≤ b → A ∈ weight_filtration_1 p _ K 1 b → flag_vanishing_condition p K n den num A →
      sum_coordinate_data p K n den ^ (n * (b - t)) * T A ∈ wronskian_bounds_of_group_data p K n t b (rel p K n den num) * weight_filtration_1 p _ K 1
          (b + n * c * b : ℕ)
def witt_weight_filtration_derivative_bound : Prop := ∀ {ι κ : Type} [Fintype ι] [Fintype κ]
    (F : κ → MvPolynomial ι (WittVector p K)) (c k : ℕ) (t b : ℝ)
  (I : Mat_100 fun _ : ι => n) (A : AnalyticCoordinateData K n ι), (∀ i, (F i).totalDegree ≤ c) →
  A ∈ wronskian_bounds_of_group_data p K n t k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (F i)) * weight_filtration_1 p _ K 1 b →
  D p K I A ∈ wronskian_bounds_of_group_data p K n (t - finrank_adjoin_le_card_of_galois_labels p 1 I) k (fun i => witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) (F i)) * weight_filtration_1 p _ K 1
      (b + c * k)
def witt_coordinate_filtered_span_condition : Prop := ∀ {ι : Type} [Fintype ι] (F : MvPolynomial ι (WittVector p K)) (c e : ℕ)
    (A : AnalyticCoordinateData K n ι)
  (I : Mat_100 fun _ : ι => n), 0 < n → F.totalDegree ≤ c → finrank_adjoin_le_card_of_galois_labels p 1 I < e →
  let g := (witt_vector_mv_polynomial_eval p K (exists_universal_support_polynomial p _ K) F).coeff 0 ^ p ^ (n - 1)
  g ^ e * D p K I A ∈ Submodule.span K {x | ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' ≤ finrank_adjoin_le_card_of_galois_labels p 1 I ∧ x = D p K I' (g * A)} *
      weight_filtration_1 p _ K 1 (c * e : ℕ) ∧
  ∀ (a : ℕ) (b : ℝ), A ∈ weight_filtration_1 p _ K 1 b →
      D p K I (g ^ (a + e) * A) ∈ Submodule.span K {g ^ a} * weight_filtration_1 p _ K 1 (b + c * e)
def polynomial_elimination_condition_8 : Prop := ∀ {σ ι : Type} [Fintype σ] [Fintype ι] (e : σ → ι), Function.Injective e →
  (∀ (τ : ι → ℝ) γ A, A ∈ weight_filtration_1 p _ K (τ ∘ e) γ → pull p K n e A ∈ weight_filtration_1 p _ K τ γ) ∧
  (∀ I, ∃ I', finrank_adjoin_le_card_of_galois_labels p 1 I' = finrank_adjoin_le_card_of_galois_labels p 1 I ∧ ∀ A, pull p K n e (D p K I A) = D p K I' (pull p K n e A)) ∧
  (∀ (S : Type) [CommRing S] [Algebra K S] (x : WittCoordinateLift p ι S) A, ev K _ x (pull p K n e A) =
      ev K _ (x ∘ e) A) ∧
  (∀ h, pull p K n e (disjoint_average_norm_dist_bounds p _ K h) = disjoint_average_norm_dist_bounds p _ K (rename e h)) ∧
  ∀ {κ κ' : Type} (e' : κ → κ') (r : WittCoordinateLift p κ (AnalyticCoordinateData K n σ)) (r' : WittCoordinateLift p κ' (AnalyticCoordinateData K n ι)) (k : ℕ),
      Function.Injective e' →
    (∀ i, MonicPlaneModel n (WittVector.map (pull p K n e).toRingHom (r i)) (r' (e' i))) →
    (associated_submodule_2 p K n k r).map (pull p K n e).toLinearMap ≤ associated_submodule_2 p K n k r'
def chart_good_locus : Prop := ∀ {ζ : Type} [Fintype ζ] (k : ℕ) (R : AnalyticCoordinateData K n ζ), 0 < n → R ∈ weight_filtration_1 p _ K 1 k →
  ∃ R' : AnalyticCoordinateData K n (Option ζ), R' ∈ weighted_polynomial_subspace p _ K 1 (n * k : ℕ) ∧ (R ≠ 0 → R' ≠ 0) ∧
    ∀ (S : Type) [Field S] [Algebra K S] (x : WittCoordinateLift p (Option ζ) S) (y : WittCoordinateLift p ζ S),
        (x none).coeff 0 ≠ 0 →
      (∀ w, x (some w) = x none * y w) → ev K _ x R' =
          ((x none).coeff 0 ^ p ^ (n - 1)) ^ (n * k) * ev K _ y R
def left_coordinate_data (a : α) : AnalyticCoordinateData K n (α ⊕ β) := (exists_universal_support_polynomial p (fun _ : α ⊕ β => n) K (.inl a)).coeff 0 ^ p ^ (n - 1)
end

def GrowthDualityHypotheses : Prop := ∀ (p : ℕ) [Fact p.Prime] (K : Type) [Field K] [CharP K p] (n : ℕ),
  (∀ (α β : Type) [Fintype α] [Fintype β] (den : MvPolynomial α (WittVector p K))
      (num : β → MvPolynomial α (WittVector p K)),
    finite_pair_condition p K n den num) ∧ witt_weight_filtration_derivative_bound p K n ∧ witt_coordinate_filtered_span_condition p K n ∧ polynomial_elimination_condition_8 p K n ∧ chart_good_locus p K n
end w_arith.exists_symplectic_action_with_shift.cartier_image_condition

end

end
