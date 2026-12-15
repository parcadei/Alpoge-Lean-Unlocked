import P.MapAevalEqZeroOfKerLe_M84417

set_option autoImplicit false
noncomputable section
open MvPolynomial SmoothHypersurfaces_1 Set
namespace ProjectiveVarieties_1.E.PolynomialValuation_3
variable {s N d c : ℕ} {A B J : Type} [CommRing A] [CommRing B]
theorem two_sided_phase_product_identity {n κ : Type} [Fintype n] [DecidableEq n] [Fintype κ] (I : Ideal A) (w : n → κ → A) (v : κ → n → A) (h : ∀ ι : n → κ, (Matrix.of fun a => v (ι a)).det ∈ I) :
    (Matrix.of fun a b => ∑ β, w a β * v β b).det ∈ I := by
  have e : (Matrix.of fun a b => ∑ β, w a β * v β b).det = (Matrix.detRowAlternating (n := n) (R := A)).toMultilinearMap fun a => ∑ β, w a β • v β :=
    congrArg Matrix.det (Matrix.ext fun a b => (Finset.sum_apply b _ fun β => w a β • v β).symm)
  rw [e, MultilinearMap.map_sum]
  refine sum_mem fun ι _ => ?_
  rw [MultilinearMap.map_smul_univ]
  exact I.mul_mem_left _ (h ι)
def height_estimate_of_quartic_duplication (F : matrix_coordinate_polynomial s N A) (z : RelationTerm s N → A) : is_polynomial_map N A := aeval (fun q => if q.1 = 0 then X q.2 else C (z q)) F
def exists_combined_theta_data (c : ℕ) (G : J → is_polynomial_map N A) : J ⊕ (Fin c → J) × (Fin c → Fin N) → is_polynomial_map N A := Sum.elim G fun u => row_100 G u.1 u.2
def valuation_bound_weighted_family (F : matrix_coordinate_polynomial s N A) (r : Fin N × Fin N) : matrix_coordinate_polynomial s N A := ∑ l, X (l, r.2) * pderiv (l, r.1) F
theorem evaluation_mem_span_generators {F : matrix_coordinate_polynomial s N A} (h : matrix_polynomial_degree_bound d F) (z : RelationTerm s N → A) : height_estimate_of_quartic_duplication F z ∈ Submodule.span A (range (exists_ratio_generators d F)) := by
  have e : ∀ F : matrix_coordinate_polynomial s N A, height_estimate_of_quartic_duplication F z = eval (fun q => C (z (q.1.succ, q.2))) (block_matrix_data.normalized_coordinate_ratio F) := fun F => by
    unfold height_estimate_of_quartic_duplication
    induction F using MvPolynomial.induction_on with
    | C a => simp [block_matrix_data.normalized_ratio_const]
    | add p q hp hq => simp only [map_add, hp, hq]
    | mul_X p q hp =>
      obtain ⟨l, i⟩ := q
      simp only [map_mul, hp]
      refine congrArg _ (Fin.cases ?_ (fun l => ?_) l) <;> simp [block_matrix_data.normalized_coordinate_ratio_zero_row, block_matrix_data.normalized_coordinate_ratio_succ]
  rw [e, eval_eq']
  refine sum_mem fun β _ => ?_
  simp only [← map_pow, ← map_prod]
  rw [mul_comm, C_mul']
  exact Submodule.smul_mem _ _ (block_matrix_data.map_aeval_eq_zero_of_ker_le (block_matrix_data.hom h) (AlgHom.id _ _) β)
variable (ψ : A →+* B)
theorem map_quartic_duplication (F : matrix_coordinate_polynomial s N A) (z : RelationTerm s N → A) : map ψ (height_estimate_of_quartic_duplication F z) = height_estimate_of_quartic_duplication (map ψ F) (ψ ∘ z) := by
  unfold height_estimate_of_quartic_duplication
  induction F using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p q hp => simp only [map_mul, hp, map_X, aeval_X, apply_ite (map ψ), map_C, Function.comp_apply]
theorem map_combined_theta_data (G : J → is_polynomial_map N A) (u : J ⊕ (Fin c → J) × (Fin c → Fin N)) : map ψ (exists_combined_theta_data c G u) = exists_combined_theta_data c (fun j => map ψ (G j)) u := by
  obtain u | u := u
  · rfl
  · exact (RingHom.map_det _ _).trans (congrArg Matrix.det (Matrix.ext fun _ _ => pderiv_map.symm))
theorem eval_map_weighted_family (F : matrix_coordinate_polynomial s N A) (z : RelationTerm s N → A) (r : Fin N × Fin N) : eval (ψ ∘ z) (valuation_bound_weighted_family (map ψ F) r) = ψ (eval z (valuation_bound_weighted_family F r)) := by
  rw [show valuation_bound_weighted_family (map ψ F) r = map ψ (valuation_bound_weighted_family F r) by simp only [valuation_bound_weighted_family, map_sum, map_mul, map_X, pderiv_map], eval_map, eval₂_comp]
variable [Fintype J] {F : matrix_coordinate_polynomial s N A} {z : J → RelationTerm s N → A} {m : Fin N × Fin N → J → A}
theorem weighted_evaluation_sum_delta : (∀ (Y : Matrix (Fin N) (Fin N) A) u, ∑ t, m u t * eval (z t) (transform_matrix_polynomial Y F) = Y u.1 u.2) ↔ ∀ u r, ∑ t, m u t * eval (z t) (valuation_bound_weighted_family F r) = if u = r then 1 else 0 := by
  have e : ∀ Y : Matrix (Fin N) (Fin N) A, transform_matrix_polynomial Y F = ∑ r : Fin N × Fin N, C (Y r.1 r.2) * valuation_bound_weighted_family F r := fun Y => by
    simp only [transform_matrix_polynomial, valuation_bound_weighted_family, Finset.mul_sum, ← Fintype.sum_prod_type']
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type_right]
  simp only [e, map_sum, map_mul, eval_C]
  refine ⟨fun h u r => ?_, fun h Y u => ?_⟩
  · simpa using h (fun i j => if (i, j) = r then 1 else 0) u
  · simp only [Finset.mul_sum, mul_left_comm (m u _)]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, h]
theorem map_weighted_eval_sum_iff (u r : Fin N × Fin N) : (∑ t, ψ (m u t) * eval (ψ ∘ z t) (valuation_bound_weighted_family (map ψ F) r) = if u = r then 1 else 0) ↔ ψ (∑ t, m u t * eval (z t) (valuation_bound_weighted_family F r)) = ψ (if u = r then 1 else 0) := by
  simp only [eval_map_weighted_family, map_sum, map_mul, apply_ite ψ, map_one, map_zero]
theorem variable_pow_eq_sum_iff_map (l : Fin N) (e : ℕ) (q : J ⊕ (Fin c → J) × (Fin c → Fin N) → is_polynomial_map N A) : X l ^ e = ∑ j, map ψ (q j) * exists_combined_theta_data c (fun t => height_estimate_of_quartic_duplication (map ψ F) (ψ ∘ z t)) j ↔
    map ψ (X l ^ e) = map ψ (∑ j, q j * exists_combined_theta_data c (fun t => height_estimate_of_quartic_duplication F (z t)) j) := by
  simp only [map_pow, map_X, map_sum, map_mul, map_combined_theta_data, map_quartic_duplication]
theorem finrank_add_one_of_cyclic_ker (h : matrix_polynomial_degree_bound d F) {e : ℕ} (H : ∀ l, ∃ q : _ → is_polynomial_map N A, X l ^ e = ∑ j, q j * exists_combined_theta_data c (fun t => height_estimate_of_quartic_duplication F (z t)) j) : polynomial_map_family_condition c (exists_ratio_generators d F) := fun k _ φ x o => by
  by_contra! n
  obtain ⟨l, xl⟩ := Function.ne_iff.1 o.1
  obtain ⟨q, H⟩ := H l
  choose w hw using fun t => (Submodule.mem_span_range_iff_exists_fun A).1 (evaluation_mem_span_generators h (z t))
  have : X l ^ e ∈ RingHom.ker (eval₂Hom φ x) := H ▸ sum_mem fun j _ => Ideal.mul_mem_left _ _ (by
    obtain t | u := j
    · exact o.2 _ (Submodule.span_le_restrictScalars A _ _ (evaluation_mem_span_generators h (z t)))
    · have := two_sided_phase_product_identity (RingHom.ker (eval₂Hom φ x)) (fun a β => C (w (u.1 a) β)) (fun β b => pderiv (u.2 b) (exists_ratio_generators d F β)) fun ι => n ι u.2
      simp only [C_mul', ← Derivation.map_smul, ← map_sum, hw] at this
      exact this)
  rw [RingHom.mem_ker, map_pow, eval₂Hom_X'] at this
  exact pow_ne_zero e xl this
theorem exists_adjoin_coeffs_of_valuation_cover [IsLocalRing A] (H : ∀ u r, ∑ t, m u t * eval (z t) (valuation_bound_weighted_family F r) = if u = r then 1 else 0) : ∃ I, IsUnit (weighted_partial_coeff_matrix I F).det := by
  classical
  by_contra! n
  let S := Finset.univ.biUnion fun r => (valuation_bound_weighted_family F r).support
  have := two_sided_phase_product_identity (IsLocalRing.maximalIdeal A) (fun u (α : S) => ∑ t, m u t * ∏ i, z t i ^ α.1 i) (fun α r => (valuation_bound_weighted_family F r).coeff α.1) fun ι => n fun u => ι u
  refine this (Eq.subst (motive := IsUnit) (Matrix.det_one.symm.trans (congrArg Matrix.det (Matrix.ext fun u r => (H u r).symm.trans ?_))) isUnit_one)
  simp only [Matrix.of_apply, Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun t _ => ?_
  rw [← Finset.mul_sum, eval_eq', Finset.sum_coe_sort S fun α => (∏ i, z t i ^ α i) * (valuation_bound_weighted_family F r).coeff α,
    Finset.sum_subset (Finset.subset_biUnion_of_mem (fun r => (valuation_bound_weighted_family F r).support) (Finset.mem_univ r)) fun α _ q => by rw [notMem_support_iff.1 q, zero_mul]]
  simp only [mul_comm]
  rfl
omit [Fintype J] in
theorem uniform_points_of_dehomogenization_2 {P : MvPolynomial J B} (h : ∀ α, P.coeff α ∈ range ψ) : ∃ Q, map ψ Q = P := by
  choose a ha using h
  exact ⟨∑ α ∈ P.support, monomial α (a α), by simp only [map_sum, map_monomial, ha, ← P.as_sum]⟩
end ProjectiveVarieties_1.E.PolynomialValuation_3
