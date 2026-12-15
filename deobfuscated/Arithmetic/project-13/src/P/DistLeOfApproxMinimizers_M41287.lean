import P.LiftedFieldBasisOne_M19389
import P.LiftedFieldBasisOne_M97292
import P.TranslatedFrame_M71539
import P.WeightedMatrixConditionDirectSum_M50401

section

open Filter
open scoped NNReal BigOperators

noncomputable section

namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (SquareCornerBounds unit_action_hom Sig_100)

namespace modular_matrix_condition_2

variable {p : ℕ} [Fact p.Prime]

open row_add_invariance_criterion

theorem elementary_matrix_zero {σ : Type} [DecidableEq σ] (α γ : σ) :
    elementary_matrix α γ (0 : witt_vector_ring p) = 1 := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Matrix.one_apply, Pi.single_apply, eq_comm]
  · simp [elementary_matrix, Matrix.updateRow_ne hk]

theorem teichmuller_diagonal_identity {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ}
    (h : α ≠ γ) (i : ℕ)
    (t : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
    elementary_matrix α γ ((p : witt_vector_ring p) ^ i) * Matrix.diagonal
        (Function.update 1 γ (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))) =
      Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p))) *
        elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p (t : PrimeLocalAnalysis.padic_matrix_set_transform p)) := by
  ext k l
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hk : k = α
  · subst hk
    by_cases hl : l = γ
    · subst hl
      simp [elementary_matrix, h, mul_comm]
    · simp [elementary_matrix, Pi.single_apply, hl, h]
  · simp [elementary_matrix, Matrix.updateRow_ne hk, Matrix.one_apply, Function.update_apply]
    split_ifs <;> simp_all

theorem map_elementary_matrix_prime_pow {σ : Type} [DecidableEq σ] (α γ : σ) (i : ℕ) :
    (elementary_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_ring p) =
        elementary_matrix α γ ((p : witt_vector_ring p) ^ i) := by
  ext k l
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Pi.single_apply]
  · simp [elementary_matrix, Matrix.updateRow_ne hk, Matrix.one_apply]

omit [Fact p.Prime] in
theorem elementary_matrix_mul_eq_update {σ : Type} [Fintype σ] [DecidableEq σ] {α γ : σ} (h : α ≠ γ) (i : ℕ) {n : ℕ}
    (E : σ → characteristic_locus → ZMod (p ^ n)) :
    (fun k ω => ∑ β, ((elementary_matrix α γ ((p : ℤ) ^ i) k β : ℤ) : ZMod (p ^ n)) * E β ω) =
      Function.update E α fun ω => E α ω + (p : ZMod (p ^ n)) ^ i * 1 * E γ ω := by
  funext k ω
  by_cases hk : k = α
  · subst hk
    simp [elementary_matrix, Pi.single_apply, add_mul, Finset.sum_add_distrib]
  · simp [elementary_matrix, Matrix.one_apply, hk]

theorem uniformization_update_add_mul {σ : Type} [Fintype σ] [DecidableEq σ] {q : ℕ} [NeZero q]
    {E : σ → characteristic_locus → ZMod q}
    (hE : siegel_uniformization_1 fun ω k => E k ω) {α γ : σ} (h : α ≠ γ) (c : ZMod q) :
    siegel_uniformization_1 fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω := by
  let f : (σ → ZMod q) ≃ (σ → ZMod q) :=
    { toFun := fun g => Function.update g α (g α + c * g γ)
      invFun := fun g => Function.update g α (g α - c * g γ)
      left_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk]
      right_inv := fun g => by
        funext k
        by_cases hk : k = α
        · subst hk
          simp [Ne.symm h]
        · simp [Function.update_apply, hk] }
  have e : (fun ω k => Function.update E α (fun ω => E α ω + c * E γ ω) k ω) = f ∘ fun ω k =>
      E k ω := by
    funext ω k
    by_cases hk : k = α
    · subst hk
      simp [f]
    · simp [f, hk]
  rw [e]
  exact hE.comp (PrimeLocalAnalysis.uniform_fibers_of_equiv f)

end modular_matrix_condition_2

open modular_matrix_condition_2 row_add_invariance_criterion in
theorem modular_matrix_condition_holds_8 : modular_matrix_condition_2 := by
  intro lim h_loc_6413 hTU p _ _ W n ζ ξ κ hn hp hex hR hT σ _ _ E a α γ i t eva_108 hE h_loc_9611
  show ξ E (elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p t)) a = ζ E a
  have frame : ∀ c : witt_vector_ring p, IntegralDifferentialBasis (elementary_matrix α γ c) := fun c =>
    residue_ring_matrix_condition_1.lifted_basis_of_is_unit_det _ (by rw [det_elementary_matrix eva_108]; exact isUnit_one)
  have hU := uniformization_update_add_mul hE eva_108 ((p : ZMod (p ^ n)) ^ i * 1)
  have sum := elementary_matrix_mul_eq_update (p := p) eva_108 i E
  have int : ξ E (elementary_matrix α γ ((p : witt_vector_ring p) ^ i)) a = ζ E a := by
    have hU' := (congrArg (fun Z : σ → characteristic_locus → ZMod (p ^ n) => siegel_uniformization_1 fun ω k => Z k ω) sum).mpr hU
    have pull := hR.pull E (elementary_matrix α γ ((p : ℤ) ^ i)) 1 a hE hU'
        (residue_ring_matrix_condition_1.lifted_basis_of_is_unit_det 1 (by simp))
    have e : 1 * (elementary_matrix α γ ((p : ℤ) ^ i)).map (Int.cast : ℤ → witt_vector_ring p) =
        elementary_matrix α γ ((p : witt_vector_ring p) ^ i) := by
      rw [Matrix.one_mul, map_elementary_matrix_prime_pow]
    exact (congrArg (fun M => ξ E M a) e).symm.trans <| pull.symm.trans <|
      (congrArg (fun Z => ξ Z 1 a) sum).trans <| (hR.base _ a hU).trans
          (hR.finite_polynomial_system_estimate E a α γ i 1 eva_108 hE h_loc_9611)
  by_cases ht : t = 0
  · subst ht
    have e : elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p 0) = 1 := by
      rw [WittVector.teichmuller_zero, mul_zero, elementary_matrix_zero]
    exact (congrArg (fun M => ξ E M a) e).trans (hR.base E a hE)
  set u : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := Units.mk0 t ht
  have local_condition_of_not_dvd : WittVector.teichmuller p t = WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p) := rfl
  have diag : ∀ E' : σ → characteristic_locus → ZMod (p ^ n), siegel_uniformization_1 (fun ω k => E' k ω) →
      ξ E' (Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p))))
          a = ζ E' a := by
    intro E' hle_121
    have h := hTU lim p W n ζ ξ κ hn hp hex hR hT E' a
        (Function.update (1 : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) γ u) hle_121
    have e : (Matrix.diagonal fun k => WittVector.teichmuller p
        ((Function.update (1 : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) γ u k : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) :
            PrimeLocalAnalysis.padic_matrix_set_transform p)) =
        Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p))) := by
      congr 1
      funext k
      by_cases hk : k = γ
      · subst hk
        simp
      · simp [hk]
    exact (congrArg (fun M => ξ E' M a) e).symm.trans h
  have move := h_loc_6413 lim p W n ζ ξ κ hn hp hex hR hT _ a
      (finite_matrix_condition.det_teichmuller_update γ u) diag E _ hE
    (frame ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p)))
  have e : Matrix.diagonal (Function.update 1 γ (WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p))) *
      elementary_matrix α γ ((p : witt_vector_ring p) ^ i * WittVector.teichmuller p (u : PrimeLocalAnalysis.padic_matrix_set_transform p)) =
      scale_witt_column γ u (elementary_matrix α γ ((p : witt_vector_ring p) ^ i)) := by
    rw [← teichmuller_diagonal_identity eva_108 i u, finite_matrix_condition.mul_diagonal_eq_scale_witt_column]
  obtain ⟨N, keep, tor⟩ := hR.witt_transform_of_linear_independent E γ hE
  have h := tor (elementary_matrix α γ ((p : witt_vector_ring p) ^ i)) a u (frame _)
  beta_reduce at h keep
  rw [int] at h
  rw [local_condition_of_not_dvd]
  exact move.symm.trans <| (congrArg (fun M => ξ E M a) e).trans <| teichmuller_diagonal_identity_1.eq_of_square_corner_bounds_1
      lim N (keep a) _ h

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open scoped NNReal
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 w_arith.AllDegreesForm_1

namespace residue_matrix_condition_2

variable {p : ℕ} [Fact p.Prime]

theorem prime_dvd_of_zero_witt_coeff {x : witt_vector_ring p} (hx : x.coeff 0 = 0) : (p : witt_vector_ring p) ∣ x := by
  have exists_det_difference_representation : x ∈ RingHom.ker (WittVector.constantCoeff : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p) := by
    rw [RingHom.mem_ker, WittVector.constantCoeff_apply, hx]
  rwa [WittVector.ker_constantCoeff, Ideal.mem_span_singleton] at exists_det_difference_representation

def padic_unit_lift {u : witt_vector_ring p} (hu : IsUnit u) : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ :=
  (hu.map (WittVector.constantCoeff : witt_vector_ring p →+* PrimeLocalAnalysis.padic_matrix_set_transform p)).unit

theorem residue_unit_eq_constant_coeff {u : witt_vector_ring p} (hu : IsUnit u) : (padic_unit_lift hu : PrimeLocalAnalysis.padic_matrix_set_transform p) =
    u.coeff 0 := by
  simp [padic_unit_lift, WittVector.constantCoeff_apply]

def witt_unit_inverse {u : witt_vector_ring p} (hu : IsUnit u) : witt_vector_ring p :=
  WittVector.teichmuller p (((padic_unit_lift hu)⁻¹ : (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ) : PrimeLocalAnalysis.padic_matrix_set_transform p) * u

theorem residue_lift_mul_principal_unit {u : witt_vector_ring p} (hu : IsUnit u) :
    WittVector.teichmuller p (padic_unit_lift hu : PrimeLocalAnalysis.padic_matrix_set_transform p) * witt_unit_inverse hu = u := by
  rw [witt_unit_inverse, ← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]

theorem normalized_unit_coeff_zero {u : witt_vector_ring p} (hu : IsUnit u) : (witt_unit_inverse hu).coeff 0 = 1 := by
  rw [← WittVector.constantCoeff_apply, witt_unit_inverse, map_mul, WittVector.constantCoeff_apply,
    WittVector.teichmuller_coeff_zero, WittVector.constantCoeff_apply, ← residue_unit_eq_constant_coeff hu,
        Units.inv_mul]

theorem prime_dvd_principal_unit_sub_one {u : witt_vector_ring p} (hu : IsUnit u) : (p : witt_vector_ring p) ∣ witt_unit_inverse hu - 1 := by
  apply prime_dvd_of_zero_witt_coeff
  rw [← WittVector.constantCoeff_apply, map_sub, map_one, WittVector.constantCoeff_apply,
      normalized_unit_coeff_zero, sub_self]

theorem is_unit_principal_unit {u : witt_vector_ring p} (hu : IsUnit u) : IsUnit (witt_unit_inverse hu) :=
  ((padic_unit_lift hu)⁻¹.isUnit.map (WittVector.teichmuller p)).mul hu

theorem lifted_field_basis_diagonal_mul {A σ : Type} [DecidableEq σ] [Fintype σ] {v : σ → witt_vector_ring p}
    (wed_100 : ∀ α, (v α).coeff 0 = 1) {w : Matrix σ A (witt_vector_ring p)} (hw : IntegralDifferentialBasis w) :
             IntegralDifferentialBasis (Matrix.diagonal v * w) := by
  have hrows : (fun α l => ((Matrix.diagonal v * w) α l).coeff 0) = fun α l => (w α l).coeff 0 := by
    funext α l
    rw [Matrix.diagonal_mul, ← WittVector.constantCoeff_apply, map_mul,
        WittVector.constantCoeff_apply, wed_100, one_mul,
      WittVector.constantCoeff_apply]
  unfold IntegralDifferentialBasis
  rw [hrows]
  exact hw

end residue_matrix_condition_2

open residue_matrix_condition_2 in
theorem residue_matrix_condition_holds_2 : residue_matrix_condition_2 := by
  intro h_loc_4797 h_le_3359 h_arg_3135 h_ne_79 p _ _ W n ζ ξ κ hn hp2 hex h_loc_20120 hT A σ _ _ _ Z w a u int_109 hw hu
  classical
  set t : σ → (PrimeLocalAnalysis.padic_matrix_set_transform p)ˣ := fun α => padic_unit_lift (hu α)
  set v : σ → witt_vector_ring p := fun α => witt_unit_inverse (hu α)
  have h_loc_21243 : (Matrix.of fun α l => u α * w α l) =
      Matrix.diagonal (fun α => WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p)) *
          (Matrix.diagonal v * w) := by
    ext α l
    rw [Matrix.of_apply, Matrix.diagonal_mul, Matrix.diagonal_mul, ← mul_assoc,
        residue_lift_mul_principal_unit]
  have h_loc_22966 : IsUnit (Matrix.diagonal fun α =>
      WittVector.teichmuller p (t α : PrimeLocalAnalysis.padic_matrix_set_transform p)).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => (t α).isUnit.map (WittVector.teichmuller p)
  have h_loc_17553 : IsUnit (Matrix.diagonal v).det := by
    rw [Matrix.det_diagonal]
    exact IsUnit.prod_univ_iff.mpr fun α => is_unit_principal_unit (hu α)
  rw [h_loc_21243, h_le_3359 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT _ a h_loc_22966
      (fun E hE => h_arg_3135 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT E a t hE) Z _ int_109
      (lifted_field_basis_diagonal_mul (fun α => normalized_unit_coeff_zero (hu α)) hw),
    h_le_3359 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT _ a h_loc_17553
      (fun E hE => h_ne_79 h_loc_4797 p W n ζ ξ κ hn hp2 hex h_loc_20120 hT E a v hE fun α =>
          prime_dvd_principal_unit_sub_one (hu α)) Z w int_109 hw]

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ}

def witt_row_matrix_1 {A : Type} (r : A → witt_vector_ring p) : Matrix Unit A (witt_vector_ring p) := Matrix.of fun _ => r

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

def finite_modular_transfer : Prop := independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → ∀ l, local_index_bounded ξ l →
    local_measure_distance_bound ξ l

def residue_entropy_dist_bound : Prop := prime_measure_square_corner_bounds → independent_sum_bound fun {p} _ _ _ {n} ζ ξ κ => SumPullbackCompatibility ζ ξ κ →
  ∀ κ₁ l, IndependentSumAdditivity ζ κ κ₁ l → ∀ {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z Z' : A → characteristic_locus → ZMod (p ^ n)) (V : B → characteristic_locus → ZMod (p ^ n)),
    siegel_uniformization_1 (fun ω α => Sum.elim Z V α ω) → siegel_uniformization_1 (fun ω α => Sum.elim Z' V α ω) →
    (∀ b, ∃ N, level_set_compatibility ζ ξ (Sum.elim Z V) (.inr b) N ∧
        level_set_compatibility ζ ξ (Sum.elim Z' V) (.inr b) N) →
    ∀ (b : B) (k : A) (c : ℕ) (t : PrimeLocalAnalysis.padic_matrix_set_transform p) (j : Fin n),
      dist (ξ (Sum.elim Z V) (witt_coordinate_row_1 b k c t) (Pi.single ((), j) 1))
        (ξ (Sum.elim Z' V) (witt_coordinate_row_1 b k c t) (Pi.single ((), j) 1)) ≤
            4 * l * √(PrimeLocalAnalysis.H fun ω => Z k ω - Z' k ω)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102.number_field_zeta_condition w_arith.AllDegreesForm_1

def local_index_bound_transfer : Prop := prime_measure_square_corner_bounds → exists_teichmuller_expansion_mod_pow → is_prime_residue → residue_entropy_dist_bound →
  independent_sum_bound fun ζ ξ κ => SumPullbackCompatibility ζ ξ κ → ∀ κ₁ l, IndependentSumAdditivity ζ κ κ₁ l → local_index_bounded ξ l

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open w_arith.AllDegreesForm_1

theorem modular_transfer_of_reduction (digits : exists_teichmuller_expansion_mod_pow) (valuation_matrix_of_block_normal_form : is_prime_residue) (leaf : residue_entropy_dist_bound)
    (witt_row_matrix_1 : local_index_bound_transfer) (reduce : finite_modular_transfer) : modular_prime_condition_1 := by
  intro lim p _ _ W n ζ ξ κ hn hp ex rule fr κ₁ l hz
  exact reduce p W n ζ ξ κ hn hp ex rule fr l
    (witt_row_matrix_1 lim digits valuation_matrix_of_block_normal_form leaf p W n ζ ξ κ hn hp ex rule fr κ₁ l hz)

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

section

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100
open Ari_102 Ari_102.number_field_zeta_condition MetricCone w_arith.AllDegreesForm_1
open Ari_102.Pri_101 (RelatedMatrixImages SquareCornerBounds induced_element_map)

namespace finite_modular_transfer

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : PrimeLocalAnalysis.prime_measure_space_2 p} {n : ℕ} {ζ : IndependentSum W n}
  {ξ : local_measure_index W n} {κ : ℝ}

theorem witt_matrix_uniformization (rule : SumPullbackCompatibility ζ ξ κ) {l : ℝ≥0} (one : local_index_bounded ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] [DecidableEq σ] (Z Z' : A → characteristic_locus → ZMod (p ^ n))
        (w : Matrix σ A (witt_vector_ring p))
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (hZ' : siegel_uniformization_1 fun ω α => Z' α ω) (hw : IntegralDifferentialBasis w) (x : σ × Fin n) :
    dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
      4 * (l * n) * ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω) := by
  let i : Unit ↪ σ := ⟨fun _ => x.1, fun _ _ _ => rfl⟩
  have approximation_neighborhood : ∀ q : σ × Fin n, q.1 ∉ Set.range i → (Pi.single x 1 : σ × Fin n → ℝ≥0) q = 0 := by
    intro q hq
    have eva_108 : q ≠ x := fun h => hq ⟨(), (congrArg Prod.fst h).symm⟩
    exact Pi.single_eq_of_ne eva_108 1
  have restrict : (fun q : Unit × Fin n => (Pi.single x 1 : σ × Fin n → ℝ≥0) (i q.1, q.2)) =
      Pi.single ((), x.2) 1 := by
    funext q
    obtain ⟨⟨⟩, j⟩ := q
    show (Pi.single x 1 : σ × Fin n → ℝ≥0) (x.1, j) =
        (Pi.single ((), x.2) 1 : Unit × Fin n → ℝ≥0) ((), j)
    rw [Pi.single_apply, Pi.single_apply]
    exact if_congr (by simp [Prod.ext_iff]) rfl rfl
  have frame : IntegralDifferentialBasis (w.submatrix i id) := hw.comp i i.injective
  rw [rule.sub Z w i _ int_109 hw approximation_neighborhood, rule.sub Z' w i _ hZ' hw approximation_neighborhood, restrict]
  exact one Z Z' _ x.2 int_109 hZ' frame

theorem weight_zero_of_lifted_basis (rule : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Y : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (hY : siegel_uniformization_1 fun ω α => Y α ω)
    (hw : IntegralDifferentialBasis w) :
    ξ Y w 0 = (0 : ℝ≥0) • ξ Y w 0 := by
  have h := rule.smul Y w (0 : ℝ≥0) (0 : σ × Fin n → ℝ≥0) hY hw
  rwa [_root_.smul_zero] at h

theorem dist_le_of_approx_minimizers (rule : SumPullbackCompatibility ζ ξ κ) {l : ℝ≥0} (one : local_index_bounded ξ l) {A σ : Type}
    [Fintype A]
    [DecidableEq A] [Fintype σ] (Z Z' : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
        (a : σ × Fin n → ℝ≥0)
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (hZ' : siegel_uniformization_1 fun ω α => Z' α ω) (hw : IntegralDifferentialBasis w) :
    dist (ξ Z w a) (ξ Z' w a) ≤ 4 * (l * n * ∑ x, (a x : ℝ)) * ∑ α,
        √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω) := by
  classical
  set S := ∑ α, √(PrimeLocalAnalysis.H fun ω => Z α ω - Z' α ω)
  have key : ∀ s : Finset (σ × Fin n), dist (ξ Z w fun q => if q ∈ s then a q else 0)
      (ξ Z' w fun q => if q ∈ s then a q else 0) ≤ 4 * (l * n * ∑ x ∈ s, (a x : ℝ)) * S := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have e : (fun q : σ × Fin n => if q ∈ (∅ : Finset (σ × Fin n)) then a q else 0) = 0 := by
        funext q
        simp
      rw [e, weight_zero_of_lifted_basis rule Z w int_109 hw, weight_zero_of_lifted_basis rule Z' w hZ' hw, MetricCone.dist_smul_smul]
      simp
    | insert x s hx ih =>
      have e : (fun q => if q ∈ insert x s then a q else 0) =
          a x • (Pi.single x 1 : σ × Fin n → ℝ≥0) + fun q => if q ∈ s then a q else 0 := by
        funext q
        by_cases h : q = x
        · subst h
          simp [hx]
        · simp [h]
      rw [e, rule.add Z w _ _ int_109 hw, rule.add Z' w _ _ hZ' hw, rule.smul Z w _ _ int_109 hw,
          rule.smul Z' w _ _ hZ' hw,
        Finset.sum_insert hx]
      refine (MetricCone.dist_translate_scaled_sum _ _ _ _).trans ?_
      rw [MetricCone.dist_smul_smul]
      have h2 : (a x : ℝ) * dist (ξ Z w (Pi.single x 1)) (ξ Z' w (Pi.single x 1)) ≤
          a x * (4 * (l * n) * S) :=
        mul_le_mul_of_nonneg_left (witt_matrix_uniformization rule one Z Z' w int_109 hZ' hw x) (a x).2
      nlinarith [h2, ih]
  have e : (fun q => if q ∈ (Finset.univ : Finset (σ × Fin n)) then a q else 0) = a := by
    funext q
    simp
  simpa [e] using key Finset.univ

end finite_modular_transfer

theorem modular_transfer_finite : finite_modular_transfer := by
  intro p _ _ W n ζ ξ κ _ _ _ _ rule l one A σ _ _ _ Z Z' w a int_109 hZ' hw
  exact finite_modular_transfer.dist_le_of_approx_minimizers rule one Z Z' w a int_109 hZ' hw

end w_arith.AllDegreesForm_1.ExactFibreBounds.Fra_100

end

end
