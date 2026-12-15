import P.OneMemWeightFiltration_M30497
import P.ExistsAlgClosedValuationExtension_M93706
import P.ConstantDepthWeightFiltrationMono_M59981
import P.MatrixMeasureMulLe_M23272

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

private def analytic_coordinate_witt_vector : WittVector p (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) :=
  witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p)) D.den

private theorem meb_100 {Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α} {γ γ' : ℝ}
    (h : Q ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 γ)
    (hle : γ ≤ γ') : Q ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 γ' :=
  mem_iff_support_weight_le.2 fun a ha => (mem_iff_support_weight_le.1 h a ha).trans hle

private theorem prime_pow_eq_pred_mul : (p : ℝ) ^ D.n = (p : ℝ) ^ (D.n - 1) * p := by
  rw [← pow_succ, Nat.sub_add_cancel D.cast_index_pos]

private theorem prime_power_ratio_cancel (j : ℕ) : (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n =
    (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [D.prime_pow_eq_pred_mul, pow_succ, mul_div_mul_right _ _ hp]

private theorem witt_coordinate_weight_bound {j : ℕ} (hj : j < D.n) :
    D.analytic_coordinate_witt_vector.coeff j ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1
        (D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n) := by
  have hu : (0 : ℝ) ≤ 1 * p / (p : ℝ) ^ D.n := by positivity
  have hm := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.monotone_coordinate_filtration p (padic_matrix_set_transform p) D.n (ι := α) 1 hu
  have hK := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.algebra_map_mem_coordinate_filtration_zero_1 p (padic_matrix_set_transform p) D.n (ι := α) 1
      (1 * p / (p : ℝ) ^ D.n)
  have huni : ∀ a : α, MultivariatePolynomial_2.witt_coefficient_condition (w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.coordinate_complexity_filtration_1 p (padic_matrix_set_transform p) D.n 1
      (1 * p / (p : ℝ) ^ D.n)) 1 j
      (exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p) a) :=
    fun a => w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.universal_polynomial_support_bound p (padic_matrix_set_transform p) D.n (fun _ => le_rfl) a hj
  have hD := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.witt_coefficient_condition_of_family p (padic_matrix_set_transform p) hm hK zero_le_one huni D.denominator_bound_1
  have h : D.analytic_coordinate_witt_vector.coeff j ∈
      weight_filtration_1 p _ (padic_matrix_set_transform p) 1 ((((D.N : ℤ) * 1 * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n)) :=
              hD j le_rfl
  refine D.meb_100 h (le_of_eq ?_)
  push_cast
  ring

private theorem witt_initial_weight_bound :
    D.analytic_coordinate_witt_vector.coeff 0 ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 (D.N / (p : ℝ) ^ (D.n - 1)) := by
  refine D.meb_100 (D.witt_coordinate_weight_bound D.cast_index_pos) (le_of_eq ?_)
  rw [mul_div_assoc, D.prime_power_ratio_cancel 0, pow_zero, mul_one_div]

private theorem denominator_lift_eq_universal_vector :
    witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift D.den = WittVector.map (algebraMap _ D.Field) D.analytic_coordinate_witt_vector := by
  have is_unit_of_matrix_base_change : (WittVector.map (algebraMap (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field)).comp
      (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p))) = witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift := by
    rw [witt_vector_mv_polynomial_eval, comp_eval₂Hom, witt_vector_mv_polynomial_eval]
    congr 1
  rw [← is_unit_of_matrix_base_change]
  rfl

private theorem universal_witt_coeff_zero_ne_zero : D.analytic_coordinate_witt_vector.coeff 0 ≠ 0 := by
  intro h
  apply D.generic_denominator_constant_coeff_ne_zero
  have exists_ad_nilpotent_eigenvector_of_row_pairings : (D.exi_109 ∘ Sum.inl : α → WittVector p D.Field) = D.mapped_polynomial_witt_lift := rfl
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings, D.denominator_lift_eq_universal_vector, WittVector.map_coeff, h, map_zero]

private theorem witt_lift_coeff_formula {j : ℕ} (hj : j < D.n) :
    ∃ B ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 (D.n * D.N * (p : ℝ) ^ (j + 1) / (p : ℝ) ^ D.n),
      algebraMap _ D.Field (D.analytic_coordinate_witt_vector.coeff 0 ^ (D.n * p ^ j)) * D.witt_lift.coeff j =
          algebraMap _ D.Field B := by
  have hE : WittVector.map (algebraMap _ D.Field) D.analytic_coordinate_witt_vector * D.witt_lift = 1 := by
    rw [← D.denominator_lift_eq_universal_vector]
    exact D.witt_denominator_mul_lift_eq_one
  exact prime_polynomial_condition_of_char_p p (padic_matrix_set_transform p) D.n D.N D.analytic_coordinate_witt_vector D.cast_index_pos D.universal_witt_coeff_zero_ne_zero
      (fun j hj => D.witt_coordinate_weight_bound hj)
    D.witt_lift hE j hj

private def projective_residue_value (e : ℕ) : Submodule (padic_matrix_set_transform p) D.Field where
  carrier := {y | ∃ Q ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1
      ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
    algebraMap _ D.Field Q = algebraMap _ D.Field (D.analytic_coordinate_witt_vector.coeff 0) ^ (D.n * e) * y}
  zero_mem' := ⟨0, Submodule.zero_mem _, by simp⟩
  add_mem' := by
    rintro y z ⟨Q, hQ, hy⟩ ⟨Q', hQ', hz⟩
    exact ⟨Q + Q', Submodule.add_mem _ hQ hQ', by rw [map_add, hy, hz, mul_add]⟩
  smul_mem' := by
    rintro c y ⟨Q, hQ, hy⟩
    refine ⟨c • Q, Submodule.smul_mem _ c hQ, ?_⟩
    simp only [Algebra.smul_def]
    rw [map_mul, hy, ← IsScalarTower.algebraMap_apply]
    ring

private theorem mem_projective_residue_iff {e : ℕ} {y : D.Field} : y ∈ D.projective_residue_value e ↔
    ∃ Q ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 ((((D.n * D.N + 1) * e : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1)),
      algebraMap _ D.Field Q = algebraMap _ D.Field (D.analytic_coordinate_witt_vector.coeff 0) ^ (D.n * e) * y := Iff.rfl

private theorem projective_residue_mono {e e' : ℕ} (h : e ≤ e') : D.projective_residue_value e ≤ D.projective_residue_value e' := by
  intro y hy
  obtain ⟨Q, hQ, h_ne_zero_775⟩ := D.mem_projective_residue_iff.1 hy
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.mem_projective_residue_iff.2 ⟨Q * D.analytic_coordinate_witt_vector.coeff 0 ^ (D.n * k),
    D.meb_100 (mul_mem_weight_filtration_add_2 hQ (pow_mem_weight_filtration_4 D.witt_initial_weight_bound _)) ?_, ?_⟩
  · have e1 : ((((D.n * D.N + 1) * e : ℕ) : ℝ)) / (p : ℝ) ^ (D.n - 1) + ((D.n * k : ℕ) : ℝ) *
        (D.N / (p : ℝ) ^ (D.n - 1)) =
        (((D.n * D.N + 1) * e + D.n * k * D.N : ℕ) : ℝ) / (p : ℝ) ^ (D.n - 1) := by
      push_cast
      ring
    rw [e1]
    refine div_le_div_of_nonneg_right ?_ hs.le
    exact_mod_cast (Nat.le_add_right _ k).trans (le_of_eq (by ring))
  · rw [map_mul, map_pow, h_ne_zero_775, show D.n * (e + k) = D.n * e + D.n * k by ring, pow_add]
    ring

private theorem projective_residue_value_mul {e e' : ℕ} {y z : D.Field} (hy : y ∈ D.projective_residue_value e) (hz : z ∈ D.projective_residue_value e') :
    y * z ∈ D.projective_residue_value (e + e') := by
  obtain ⟨Q, hQ, h_ne_zero_775⟩ := D.mem_projective_residue_iff.1 hy
  obtain ⟨Q', hQ', hQz⟩ := D.mem_projective_residue_iff.1 hz
  refine D.mem_projective_residue_iff.2 ⟨Q * Q', D.meb_100 (mul_mem_weight_filtration_add_2 hQ hQ') (le_of_eq ?_), ?_⟩
  · push_cast
    ring
  · rw [map_mul, h_ne_zero_775, hQz, mul_add, pow_add]
    ring

private theorem one_mem_residue_level_zero : (1 : D.Field) ∈ D.projective_residue_value 0 := by
  have h := w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.constant_mem_weight_filtration p (padic_matrix_set_transform p) (dep := fun _ : α => D.n) 1 (1 : padic_matrix_set_transform p)
  rw [C_1] at h
  exact D.mem_projective_residue_iff.2 ⟨1, D.meb_100 h (le_of_eq (by simp)), by simp⟩

private theorem pow_mem_projective_residue {e : ℕ} {y : D.Field} (hy : y ∈ D.projective_residue_value e) (k : ℕ) :
    y ^ k ∈ D.projective_residue_value (k * e) := by
  induction k with
  | zero => simpa using D.one_mem_residue_level_zero
  | succ k ih =>
    rw [pow_succ, add_mul, one_mul]
    exact D.projective_residue_value_mul ih hy

private theorem coordinate_lift_coeff_mem (a : α) {j : ℕ} (hj : j < D.n) :
    (D.mapped_polynomial_witt_lift a).coeff j ∈ D.projective_residue_value (p ^ j) := by
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hX : (exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p) a).coeff j ∈
      weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 ((((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) *
              (1 * p / (p : ℝ) ^ D.n)) :=
    w_arith.exists_symplectic_action_with_shift.IndicatorDecomposition.universal_polynomial_support_bound p (padic_matrix_set_transform p) D.n (τ := 1) (t₀ := 1)
        (fun _ => le_rfl) a hj j le_rfl
  refine D.mem_projective_residue_iff.2 ⟨(exists_universal_support_polynomial p (fun _ : α => D.n) (padic_matrix_set_transform p) a).coeff j * D.analytic_coordinate_witt_vector.coeff 0 ^ (D.n * p ^ j),
    D.meb_100 (mul_mem_weight_filtration_add_2 hX (pow_mem_weight_filtration_4 D.witt_initial_weight_bound _)) (le_of_eq ?_), ?_⟩
  · have e1 : (((1 : ℤ) * (p : ℤ) ^ j : ℤ) : ℝ) * (1 * p / (p : ℝ) ^ D.n) =
        (p : ℝ) ^ j / (p : ℝ) ^ (D.n - 1) := by
      rw [← D.prime_power_ratio_cancel j]
      push_cast
      ring
    rw [e1]
    field_simp
    push_cast
    ring
  · rw [map_mul, map_pow, mul_comm]
    rfl

private theorem witt_lift_coeff_mem {j : ℕ} (hj : j < D.n) : D.witt_lift.coeff j ∈ D.projective_residue_value (p ^ j) := by
  obtain ⟨B, hB, h_loc_14001⟩ := D.witt_lift_coeff_formula hj
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  refine D.mem_projective_residue_iff.2 ⟨B, D.meb_100 hB ?_, by rw [← h_loc_14001, map_pow]⟩
  rw [mul_div_assoc, D.prime_power_ratio_cancel j, ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hs.le
  push_cast
  nlinarith [pow_nonneg (Nat.cast_nonneg p : (0 : ℝ) ≤ p) j]

private theorem combined_lift_coeff_mem (v : RelationTerm fun _ : Option α => D.n) :
    ((fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) v.1.1).coeff v.1.2 ∈ D.projective_residue_value
        (p ^ v.1.2) := by
  obtain ⟨⟨o, j⟩, hj⟩ := v
  cases o with
  | none => exact D.witt_lift_coeff_mem hj
  | some a => exact D.coordinate_lift_coeff_mem a hj

private theorem monomial_mem_projective_residue (m : Mat_100 fun _ : Option α => D.n) :
    ev (padic_matrix_set_transform p) _ (fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) (monomial m (1 : padic_matrix_set_transform p)) ∈
      D.projective_residue_value (Finsupp.weight (fun v : RelationTerm (fun _ : Option α => D.n) => p ^ v.1.2) m) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · rw [monomial_zero', C_1, map_one, map_zero]
    exact D.one_mem_residue_level_zero
  · intro f g hf hg
    rw [← mul_one (1 : padic_matrix_set_transform p), ← monomial_mul_monomial, map_mul, map_add]
    exact D.projective_residue_value_mul hf hg
  · intro v k
    rw [← X_pow_eq_monomial, map_pow, Finsupp.weight_single, smul_eq_mul]
    have h : ev (padic_matrix_set_transform p) _ (fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) (X v) =
        ((fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) v.1.1).coeff v.1.2 := by
      rw [ev, aeval_X]
    rw [h]
    exact D.pow_mem_projective_residue (D.combined_lift_coeff_mem v) k

private theorem adjoint_weight_eq_scaled_weight (m : Mat_100 fun _ : Option α => D.n) :
    finrank_adjoin_le_card_of_galois_labels p 1 m = (Finsupp.weight (fun v : RelationTerm (fun _ : Option α => D.n) => p ^ v.1.2) m : ℕ) /
            (p : ℝ) ^ (D.n - 1) := by
  refine Finsupp.induction_linear m ?_ ?_ ?_
  · simp [finrank_adjoin_le_card_of_galois_labels]
  · intro f g hf hg
    rw [finrank_adjoin_le_card_of_galois_labels, map_add, ← finrank_adjoin_le_card_of_galois_labels, ← finrank_adjoin_le_card_of_galois_labels, hf, hg, map_add, Nat.cast_add, add_div]
  · intro v k
    rw [finrank_adjoin_le_card_of_galois_labels, Finsupp.weight_single, Finsupp.weight_single, smul_eq_mul, nsmul_eq_mul, Pi.one_apply,
        one_mul, exists_monic_division_degree_bound,
      Nat.cast_mul, Nat.cast_pow, D.prime_power_ratio_cancel v.1.2]
    ring

theorem coordinate_transition_compatible {b : ℕ} {y : D.Field} (hy : y ∈ D.is_unit_of_specialized_block_matrix b) :
    ∃ Q ∈ weight_filtration_1 p (fun _ : α => D.n) (padic_matrix_set_transform p) 1 ((D.n * D.N + 1) * b : ℕ),
      algebraMap _ D.Field Q = algebraMap _ D.Field D.padic_coordinate_data ^ (D.n * b) * y := by
  obtain ⟨F, hF, h_lt_369⟩ := Submodule.mem_map.1 hy
  rw [AlgHom.toLinearMap_apply] at h_lt_369
  subst h_lt_369
  have hs : (0 : ℝ) < (p : ℝ) ^ (D.n - 1) := by
    have := (Fact.out : p.Prime).pos
    positivity
  have hmem : ev (padic_matrix_set_transform p) _ (fun o : Option α => o.elim D.witt_lift D.mapped_polynomial_witt_lift) F ∈ D.projective_residue_value
      (b * p ^ (D.n - 1)) := by
    rw [F.as_sum, map_sum]
    refine Submodule.sum_mem _ fun m hm => ?_
    rw [show monomial m (F.coeff m) = F.coeff m • monomial m
        (1 : padic_matrix_set_transform p) by rw [smul_monomial, smul_eq_mul, mul_one],
      map_smul]
    refine Submodule.smul_mem _ _ (D.projective_residue_mono ?_ (D.monomial_mem_projective_residue m))
    have h1 := mem_iff_support_weight_le.1 hF m hm
    rw [D.adjoint_weight_eq_scaled_weight m, div_le_iff₀ hs] at h1
    exact_mod_cast h1
  obtain ⟨Q, hQ, h_ne_zero_775⟩ := D.mem_projective_residue_iff.1 hmem
  refine ⟨Q, D.meb_100 hQ (le_of_eq ?_), ?_⟩
  · push_cast
    field_simp
  · rw [h_ne_zero_775, show D.padic_coordinate_data = D.analytic_coordinate_witt_vector.coeff 0 ^ p ^ (D.n - 1) from rfl, map_pow, ← pow_mul]
    congr 2
    ring

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end

noncomputable section
namespace w_arith.FixedDegree_1.arithmetic_polynomial_system
open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith.exists_symplectic_action_with_shift.cartier_image_condition w_arith.AllDegreesForm_1
open w_arith.V.SeparatingFormFamily (witt_evaluation_submodule)
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform)

namespace Data_1
variable {p : ℕ} [Fact p.Prime] {α β κ : Type} [Fintype α] [Fintype β] [Fintype κ]
  (D : Data_1 p α β κ)

private abbrev exists_finite_bihomogeneous_relations : Option α → WittVector p D.Field := fun o => o.elim D.witt_lift D.mapped_polynomial_witt_lift

private theorem filtration_eq_span (b : ℝ) : D.is_unit_of_specialized_block_matrix b = witt_evaluation_submodule p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) b := rfl

theorem matrix_subspace_mono {a b : ℝ} (h : a ≤ b) : D.is_unit_of_specialized_block_matrix a ≤ D.is_unit_of_specialized_block_matrix b :=
  (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)).1 h

theorem polynomial_relation_mem_ideal : (1 : D.Field) ∈ D.is_unit_of_specialized_block_matrix 0 :=
  (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)).2.1

theorem span_nat_cast_mul_le (a b : ℝ) : D.is_unit_of_specialized_block_matrix a * D.is_unit_of_specialized_block_matrix b ≤ D.is_unit_of_specialized_block_matrix (a + b) :=
  Submodule.mul_le.2 fun y hy z hz => (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)).2.2.1 a
      b y z hy hz

section bounded_adjoin_representation
open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation)
variable {η S : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] {x : η → WittVector p S}

private theorem bounded_adjoin_representation_mono_1 {c c' : ℝ} {a : WittVector p S} (h : bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x c a)
    (hc : c ≤ c') :
    bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x c' a := fun j hj =>
  (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x).1 (by gcongr) (h j hj)

private theorem witt_scalar_mem_zero_weight (w : WittVector p (padic_matrix_set_transform p)) :
    bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x 0 (WittVector.map (algebraMap (padic_matrix_set_transform p) S) w) := fun j _ => by
  rw [WittVector.map_coeff, Algebra.algebraMap_eq_smul_one, zero_mul, zero_div]
  exact Submodule.smul_mem _ _ (D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x).2.1

private theorem bounded_adjoin_prod {σ : Type} (y : σ → WittVector p S)
    (hy : ∀ a, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x 1 (y a))
    (m : σ → ℕ) (s : Finset σ) : bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x (∑ i ∈ s, m i : ℕ) (∏ i ∈ s, y i ^ m i) := by
  classical
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x
  induction s using Finset.induction_on with
  | empty => simpa using L.2.2.2.2.1 1
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    refine L.2.2.2.2.2.2.1 _ _ _ _ ?_ ih
    clear ih
    induction m i with
    | zero => simpa using L.2.2.2.2.1 1
    | succ e he =>
      rw [pow_succ]
      exact L.2.2.2.2.2.2.1 e 1 _ _ he (by exact_mod_cast hy i)

private theorem bounded_witt_evaluation {σ : Type} [Fintype σ] (y : σ → WittVector p S)
    (hy : ∀ a, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x 1 (y a)) {M : ℕ} (P : MvPolynomial σ (witt_vector_ring p))
    (hP : P.totalDegree ≤ M) :
    bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x M (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) y P) := by
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n η S x
  rw [witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_eq']
  refine Finset.sum_induction _ (bounded_adjoin_representation p (padic_matrix_set_transform p) D.n x M)
      (fun a b ha hb => (L.2.2.2.2.2.1 M a b ha hb).1)
    (bounded_adjoin_representation_mono_1 D (by simpa using L.2.2.2.2.1 0) (Nat.cast_nonneg M)) fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : (∑ i, d i : ℕ) ≤ M := by
    have := le_totalDegree hd
    rw [Finsupp.sum_fintype _ _ (fun _ => rfl)] at this
    exact this.trans hP
  have := L.2.2.2.2.2.2.1 0 _ _ _ (by exact_mod_cast witt_scalar_mem_zero_weight D (P.coeff d))
      (bounded_adjoin_prod D y hy d Finset.univ)
  exact bounded_adjoin_representation_mono_1 D this (by exact_mod_cast (zero_add _).le.trans exists_weighted_homogeneous_monic_relation)

end bounded_adjoin_representation

open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation) in
theorem padic_coordinates_mem_filtered_piece {b : ℕ} {A : AnalyticCoordinateData (padic_matrix_set_transform p) D.n (α ⊕ β)} (hA : A ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 b) :
    D.eval_padic_coordinates A ∈ D.is_unit_of_specialized_block_matrix ((D.N + 1) * b : ℕ) := by
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)
  have hme_109 : ∀ a, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) 1 (D.mapped_polynomial_witt_lift a) := fun a => L.2.2.2.1 (some a)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ l, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) (D.N + 1 : ℕ) (D.exi_109 l) := by
    rintro (a | l)
    · exact bounded_adjoin_representation_mono_1 D (hme_109 a) (by exact_mod_cast Nat.le_add_left 1 D.N)
    · have h := L.2.2.2.2.2.2.1 1 D.N _ _ (by exact_mod_cast L.2.2.2.1 none)
        (bounded_witt_evaluation D D.mapped_polynomial_witt_lift hme_109 (D.num l) (D.num_le l))
      rw [add_comm] at h
      exact h
  have h := L.2.2.2.2.2.2.2 (α ⊕ β) D.exi_109 (D.N + 1) b exists_ad_nilpotent_eigenvector_of_row_pairings (Submodule.mem_map_of_mem hA)
  rw [filtration_eq_span, Nat.cast_mul]
  exact h

open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation) in
theorem witt_constraints_le_block : D.witt_constraint_polynomials ≤ D.is_unit_of_specialized_block_matrix (D.N * D.k : ℕ) := by
  have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n (Option α) D.Field (exists_finite_bihomogeneous_relations D)
  have hr : ∀ i, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_finite_bihomogeneous_relations D) D.N (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.ρ i)) :=
      fun i =>
    bounded_witt_evaluation D D.mapped_polynomial_witt_lift (fun a => L.2.2.2.1 (some a)) (D.ρ i) (D.total_degree_le i)
  refine (Submodule.map_mono inf_le_right).trans ?_
  rw [filtration_eq_span]
  push_cast
  exact L.2.2.2.2.2.2.2 κ _ D.N D.k hr

private theorem map_coordinate_eval {ι S S' : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CommRing S']
    [Algebra (padic_matrix_set_transform p) S']
    (f : S →ₐ[padic_matrix_set_transform p] S') (z : WittCoordinateLift p ι S) (Q : AnalyticCoordinateData (padic_matrix_set_transform p) D.n ι) :
    f (ev (padic_matrix_set_transform p) _ z Q) = ev (padic_matrix_set_transform p) _ (fun l => WittVector.map f.toRingHom (z l)) Q := by
  unfold ev
  rw [← AlgHom.comp_apply, comp_aeval]
  simp [WittVector.map_coeff]

private theorem map_witt_polynomial_eval_1 {σ S S' : Type} [CommRing S] [Algebra (padic_matrix_set_transform p) S] [CommRing S']
    [Algebra (padic_matrix_set_transform p) S']
    (f : S →ₐ[padic_matrix_set_transform p] S') (z : σ → WittVector p S) (P : MvPolynomial σ (witt_vector_ring p)) :
    WittVector.map f.toRingHom (witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) z P) =
      witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (fun a => WittVector.map f.toRingHom (z a)) P := by
  unfold witt_vector_mv_polynomial_eval
  rw [← RingHom.comp_apply, comp_eval₂Hom]
  congr 2
  refine RingHom.ext fun w => WittVector.ext fun j => ?_
  simp [WittVector.map_coeff]

open w_arith.V.SeparatingFormFamily (bounded_adjoin_representation) in
theorem exists_integral_polynomial_relation {y : D.Field} (hy : y ∈ D.witt_constraint_polynomials) (hk : D.k ≤ D.k') :
    ∃ Z : AnalyticCoordinateData (padic_matrix_set_transform p) D.n α, Z ∈ weight_filtration_1 p _ (padic_matrix_set_transform p) 1 (D.N * D.k : ℕ) ∧ algebraMap _ D.Field Z = y ∧
      D.relation_term_substitution Z ∈ D.analytic_coordinate_submodule := by
  obtain ⟨G, hG, rfl⟩ := hy
  set r : WittCoordinateLift p κ (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) := fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) (D.ρ i) with hr
  refine ⟨ev (padic_matrix_set_transform p) _ r G, ?_, ?_, ?_⟩
  · have L := D.witt_evaluation_submodule_laws p (padic_matrix_set_transform p) D.n α (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) (exists_universal_support_polynomial p _ (padic_matrix_set_transform p))
    have combine_arithmetic_bounds : ∀ i, bounded_adjoin_representation p (padic_matrix_set_transform p) D.n (exists_universal_support_polynomial p _ (padic_matrix_set_transform p)) D.N (r i) := fun i =>
      bounded_witt_evaluation D _ (fun a => L.2.2.2.1 a) (D.ρ i) (D.total_degree_le i)
    obtain ⟨Z, int_109, he⟩ := L.2.2.2.2.2.2.2 κ r D.N D.k combine_arithmetic_bounds (Submodule.mem_map_of_mem hG.2)
    have lie_bracket_eq_zero_of_ne : ev (padic_matrix_set_transform p) _ r G = Z := by simpa [eval_elimination_coordinate] using he.symm
    rw [lie_bracket_eq_zero_of_ne, Nat.cast_mul]
    exact int_109
  · have h := map_coordinate_eval D (IsScalarTower.toAlgHom (padic_matrix_set_transform p) (AnalyticCoordinateData (padic_matrix_set_transform p) D.n α) D.Field) r G
    rw [IsScalarTower.coe_toAlgHom'] at h
    rw [h]
    show ev (padic_matrix_set_transform p) _ _ G = ev (padic_matrix_set_transform p) _ (fun i => witt_vector_mv_polynomial_eval p (padic_matrix_set_transform p) D.mapped_polynomial_witt_lift (D.ρ i)) G
    congr 2
    funext i
    exact map_witt_polynomial_eval_1 _ _ (D.ρ i)
  · have hinj : Function.Injective fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool) :=
        fun a b h => by
      simpa using h
    have h_inj_67 : Function.Injective fun i : κ => (some (Sum.inr i) : Option (β ⊕ κ)) :=
        fun a b h => by
      simpa using h
    have h_loc_5482 : ∀ i, w_arith.exists_symplectic_action_with_shift.Core.MonicPlaneModel D.n (WittVector.map
        (pull p (padic_matrix_set_transform p) D.n fun a : α => (Sum.inl (Sum.inl a) : (α ⊕ β) ⊕ Bool)).toRingHom
        (r i)) (D.cubic_splitting_height_estimate (some (.inr i))) := fun i j _ => by
      congr 1
      simp only [hr, cubic_splitting_height_estimate, graph_equations, witt_vector_mv_polynomial_eval, coe_eval₂Hom, eval₂_rename,
          MvPolynomial.algebraMap_eq]
      exact w_arith.V.is_adapted_family.WittBaseChange.witt_eval_substitution D.n _ id (D.ρ i)
    have h := (D.cartier_image_condition_1 _ hinj).2.2.2.2 _ r D.cubic_splitting_height_estimate D.k h_inj_67 h_loc_5482
    exact w_arith.exists_symplectic_action_with_shift.ideal_parameter_bound.witt_associated_submodule_mono hk _
        (h (Submodule.mem_map_of_mem (Submodule.mem_map_of_mem hG)))

end Data_1
end w_arith.FixedDegree_1.arithmetic_polynomial_system

end
