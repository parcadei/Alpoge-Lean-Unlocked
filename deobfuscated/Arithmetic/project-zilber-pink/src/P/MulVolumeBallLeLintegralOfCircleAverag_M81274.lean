import P.TotalDegreeConstAndCoeffLe_M83473
import P.AdjointConjugateBracketCoordinates_M27646

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding.valuation_normalization_condition
open Matrix finite_scale_index.L BinaryPolynomial_1
open scoped Kronecker
variable {ι : Type} [Fintype ι] [DecidableEq ι] {D : IsHypersurfacePresentation} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {Γ : Subring ℚ}

def elliptic_quotient_parameter {K : Type} (T : Matrix ι ι K) : ι × ι → K := fun p => T p.1 p.2
theorem kronecker_mul_vec {K : Type} [Field K] (A B T : Matrix ι ι K) : (A ⊗ₖ B) *ᵥ elliptic_quotient_parameter T = elliptic_quotient_parameter (A * T * Bᵀ) := funext fun p => by
  simp only [elliptic_quotient_parameter, mulVec, dotProduct, Fintype.sum_prod_type, kroneckerMap_apply, mul_apply, transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
theorem dot_transpose_eq_trace_mul {K : Type} [Field K] (S T : Matrix ι ι K) : elliptic_quotient_parameter Sᵀ ⬝ᵥ elliptic_quotient_parameter T = (S * T).trace := by
  simp only [elliptic_quotient_parameter, dotProduct, Fintype.sum_prod_type, trace, diag_apply, mul_apply, transpose_apply]
  rw [Finset.sum_comm]
theorem elliptic_parameter_injective {K : Type} [Field K] {S T : Matrix ι ι K} (h : elliptic_quotient_parameter S = elliptic_quotient_parameter T) : S = T := Matrix.ext fun a b => congrFun h (a, b)
theorem smul_mem_subring_matrix {K : Type} [Field K] {Γ : Subring K} {c : K} {x : Matrix ι ι K} (a : c ∈ Γ) (h : x ∈ Γ.matrix) : c • x ∈ Γ.matrix :=
  fun i j => Γ.mul_mem a (h i j)
theorem mul_vec_apply_mem_subring {K : Type} [Field K] {Γ : Subring K} {x : Matrix ι ι K} {v : ι → K} (h : x ∈ Γ.matrix) (a : ∀ j, v j ∈ Γ) (j : ι) :
    (x *ᵥ v) j ∈ Γ := sum_mem fun k _ => Γ.mul_mem (h j k) (a k)
theorem exists_power_transform_lift (j k : ι) : (Pi.single j 1 : ι → ℚ) k ∈ Γ := by
  rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]

theorem weighted_derivative_sequence {N : ℕ} (h : D.subalgebra_compatibility U N) (u : (N : ℚ)⁻¹ ∈ Γ) : ∃ p ∈ Γ.matrix, IsScaledOrthogonalProjection U p (scaled_mul_mem_filtration D.L ℚ)⁻¹ := by
  choose b p q using fun j => h.2 (Pi.single j 1)
  have n : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 h.1.ne'
  let P : transform_compatible D.n ℚ := of fun i j => (N : ℚ)⁻¹ * b j i
  have e : ∀ z, P *ᵥ z = ∑ j, z j • (N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b j) := fun z => funext fun i => by
    simp [P, mulVec, dotProduct, prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, mul_comm]
  have m : ∀ z, P *ᵥ z ∈ U := fun z => e z ▸ sum_mem fun j _ => U.smul_mem _ (U.smul_mem _ (p j))
  have a : ∀ x ∈ U, ∀ z, x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ P *ᵥ z = x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ z := fun x hx z => by
    rw [scaled_pairing_comm, scaled_pairing_comm x, e, sum_dotProduct]
    refine Finset.sum_congr rfl fun j _ => ?_
    have := q j x hx
    rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) = Pi.single j 1 from
      funext fun i => by by_cases e : i = j <;> simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, e], single_dotProduct] at this
    rw [smul_dotProduct, smul_dotProduct, ← this]; simp [n]
  refine ⟨P, fun i j => Γ.mul_mem u (intCast_mem Γ _), m, fun x hx => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero
    (killing_det_ne_zero D.mem) (funext fun i => ?_)), a, mul_nonsing_inv _ (killing_det_ne_zero D.mem).isUnit⟩
  have : Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ P *ᵥ x = Pi.single i 1 ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x := by
    rw [scaled_pairing_comm, ← a _ (m x), scaled_pairing_comm, a _ (m _), scaled_pairing_comm, a _ hx, scaled_pairing_comm]
  rw [single_dotProduct, single_dotProduct, one_mul, one_mul] at this
  rw [mulVec_sub, Pi.sub_apply, this, sub_self]; rfl

def rational_matrix_bound_base {K : Type} [Field K] (A B : Matrix ι ι K) : Matrix (ι × ι) (ι × ι) K := A ⊗ₖ 1 - 1 ⊗ₖ Bᵀ
theorem sylvester_matrix_mul_vec {K : Type} [Field K] (A B T : Matrix ι ι K) : rational_matrix_bound_base A B *ᵥ elliptic_quotient_parameter T = elliptic_quotient_parameter (A * T - T * B) := by
  rw [rational_matrix_bound_base, sub_mulVec, kronecker_mul_vec, kronecker_mul_vec]; simp; rfl
theorem matrix_ext_on_parameters {K : Type} [Field K] {A B : Matrix (ι × ι) (ι × ι) K} (h : ∀ T, A *ᵥ elliptic_quotient_parameter T = B *ᵥ elliptic_quotient_parameter T) : A = B :=
  toLin'.injective (LinearMap.ext fun v => h (of fun a b => v (a, b)))
theorem elliptic_quotient_parameter_sub {K : Type} [Field K] (S T : Matrix ι ι K) : elliptic_quotient_parameter S - elliptic_quotient_parameter T = elliptic_quotient_parameter (S - T) := rfl
theorem transpose_matrix_pair {K : Type} [Field K] (A B : Matrix ι ι K) : (rational_matrix_bound_base A B)ᵀ = rational_matrix_bound_base Aᵀ Bᵀ := by
  rw [rational_matrix_bound_base, rational_matrix_bound_base, transpose_sub, ← kroneckerMap_transpose, ← kroneckerMap_transpose, transpose_one]

structure LieRepresentationData (y : complex_coordinate_condition D.n ℝ) (U : RootCorootAxioms D.n) (Γ : Subring ℚ) (ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ) : Prop where
  r : ∀ x ∈ U, ∀ z ∈ U, ρ (ad D.L ℚ x *ᵥ z) = ρ x * ρ z - ρ z * ρ x
  q : ∃ Q : Matrix ι ι ℝ, Q.PosDef ∧ ∀ x ∈ derivation_residue_set U, (matrix_lattice_of_coprime_level ρ ℝ x)ᵀ * Q = -(Q * matrix_lattice_of_coprime_level ρ ℝ (affine_map_intertwines D.L y *ᵥ x))
  m : ∀ x ∈ U, (∀ j, x j ∈ Γ) → ρ x ∈ Γ.matrix

theorem mat_110 (fx : ∀ c : ℂ, (∀ σ : ℂ ≃+* ℂ, σ c = c) → ∃ q : ℚ, (q : ℂ) = c) (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (t : D.ultrafilter_bounded U y)
    {N : ℕ} (h : D.subalgebra_compatibility U N) (u : (N : ℚ)⁻¹ ∈ Γ) (k : (scaled_mul_mem_filtration D.L ℚ)⁻¹ ∈ Γ.matrix)
    (u' : ∀ a : ℕ, a ≤ tot_100 D.n (Fintype.card (ι × ι)) → (a : ℚ)⁻¹ ∈ Γ) {ρ₁ ρ₂ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ}
    (r₁ : LieRepresentationData y U Γ ρ₁) (r₂ : LieRepresentationData y U Γ ρ₂) : ∃ π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ, ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ₁ x = ρ₂ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ₂ x = ρ₁ x * ψ) → (ψ * π T).trace = (ψ * T).trace := by
  obtain ⟨p, p1, p2⟩ := weighted_derivative_sequence h u
  obtain ⟨a, a1, a2⟩ := (count_le_succ_height_mul_pi D U y t.1).2.2.1
  obtain ⟨Q₁, bracket_quadratic_form_le, h_loc_6458⟩ := r₁.q
  obtain ⟨Q₂, definable_formula_exists_arrays, h_loc_8733⟩ := r₂.q
  let X : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix (ι × ι) (ι × ι) ℚ :=
    { toFun := fun x => rational_matrix_bound_base (ρ₂ x) (ρ₁ x)
      map_add' := fun x z => by simp only [rational_matrix_bound_base, map_add, add_kronecker, kronecker_add, transpose_add]; abel
      map_smul' := fun c x => by
        simp only [rational_matrix_bound_base, map_smul, smul_kronecker, kronecker_smul, transpose_smul, smul_sub, RingHom.id_apply] }
  have commute_ad : ∀ x, X x = rational_matrix_bound_base (ρ₂ x) (ρ₁ x) := fun _ => rfl
  have real_coordinates : ∀ x, matrix_lattice_of_coprime_level X ℝ x = rational_matrix_bound_base (matrix_lattice_of_coprime_level ρ₂ ℝ x) (matrix_lattice_of_coprime_level ρ₁ ℝ x) := fun x => by
    ext ⟨a, b⟩ ⟨c, d⟩
    simp only [matrix_lattice_of_coprime_level, Fintype.linearCombination_apply, Matrix.sum_apply, commute_ad, rational_matrix_bound_base, Matrix.smul_apply, map_apply,
      Matrix.sub_apply,
      kroneckerMap_apply, transpose_apply, one_apply, smul_eq_mul, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    split_ifs <;> simp [mul_sub]
  have summand_witt_lift : ∀ x, (∀ j, x j ∈ Γ) → X (p *ᵥ x) ∈ Γ.matrix := fun x hx i j =>
    Γ.sub_mem (Γ.mul_mem (r₂.m _ (p2.m x) (mul_vec_apply_mem_subring p1 hx) _ _) (Γ.matrix.one_mem _ _))
      (Γ.mul_mem (Γ.matrix.one_mem _ _) (r₁.m _ (p2.m x) (mul_vec_apply_mem_subring p1 hx) _ _))
  obtain ⟨π, h_loc_14093, h_loc_9111, h_arg_10715⟩ := adjoint_rationality_of_fixed_field (X := X) fx t ((lie_normalizer_reduction_1 D U y).2 t).2.1 a1 (fun x e => by
      have := mem_centralizer_iff_ad_mul_vec_eq_zero.1 a2 x e
      rw [ad_mul_vec_eq_neg_swap, neg_eq_zero, ad_sub_1, sub_mulVec, sub_eq_zero] at this
      exact this.symm) p2 (fun x e z f => matrix_ext_on_parameters fun T => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec]
      simp only [commute_ad, sylvester_matrix_mul_vec, elliptic_quotient_parameter_sub, r₁.r x e z f, r₂.r x e z f]
      congr 1; noncomm_ring) (definable_formula_exists_arrays.kronecker bracket_quadratic_form_le.inv) (fun x e => matrix_ext_on_parameters fun T => by
      have s : Q₁ᵀ = Q₁ := bracket_quadratic_form_le.1
      have i : IsUnit Q₁.det := bracket_quadratic_form_le.det_pos.ne'.isUnit
      have : Q₁⁻¹ * (matrix_lattice_of_coprime_level ρ₁ ℝ x)ᵀ = -(matrix_lattice_of_coprime_level ρ₁ ℝ (affine_map_intertwines D.L y *ᵥ x) * Q₁⁻¹) := by
        rw [← mul_nonsing_inv_cancel_right _ (matrix_lattice_of_coprime_level ρ₁ ℝ x)ᵀ i, h_loc_6458 x e, neg_mul, mul_neg, mul_assoc,
          nonsing_inv_mul_cancel_left _ _ i]
      rw [neg_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, real_coordinates, real_coordinates, transpose_matrix_pair, kronecker_mul_vec, sylvester_matrix_mul_vec, sylvester_matrix_mul_vec, kronecker_mul_vec, transpose_nonsing_inv, s,
        mul_assoc _ Q₁⁻¹, this, ← mul_assoc, ← mul_assoc, h_loc_8733 x e]
      refine congrArg elliptic_quotient_parameter (a₂ := -_) ?_
      noncomm_ring) Γ u' fun j => ⟨summand_witt_lift _ (exists_power_transform_lift j), summand_witt_lift _ (mul_vec_apply_mem_subring k (exists_power_transform_lift j))⟩
  refine ⟨{ toFun := fun T => of fun a b => (π *ᵥ elliptic_quotient_parameter T) (a, b)
            map_add' := fun S T => elliptic_parameter_injective (mulVec_add π (elliptic_quotient_parameter S) (elliptic_quotient_parameter T))
            map_smul' := fun c T => elliptic_parameter_injective (mulVec_smul π c (elliptic_quotient_parameter T)) }, fun T => ⟨fun m a b => mul_vec_apply_mem_subring h_loc_14093 (fun j => m _ _) _,
    fun x e => (sub_eq_zero.1 (elliptic_parameter_injective ((sylvester_matrix_mul_vec _ _ _).symm.trans ?_))).symm, fun ψ e => ?_⟩⟩
  · exact (mulVec_mulVec (elliptic_quotient_parameter T) (X x) π).trans (by rw [h_loc_9111 x e, zero_mulVec]; rfl)
  · refine (dot_transpose_eq_trace_mul ψ _).symm.trans (((dotProduct_mulVec _ π (elliptic_quotient_parameter T)).trans ?_).trans (dot_transpose_eq_trace_mul ψ T))
    rw [h_arg_10715 _ fun x f => by
      rw [← mulVec_transpose, commute_ad, transpose_matrix_pair, sylvester_matrix_mul_vec, ← transpose_mul, ← transpose_mul, e x f, sub_self]; rfl]

theorem valuation_comparison_of_linear_forms {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] Matrix ι ι ℚ} {i : Matrix ι ι ℚ} (ist_101 : i * i = -1) (ite_101 : ∀ x ∈ U, i * ρ x = ρ x * i)
    (polynomial_index_of_pair : i ∈ Γ.matrix) (u : ((2 : ℕ) : ℚ)⁻¹ ∈ Γ) {B : Subalgebra ℚ (Matrix ι ι ℚ)}
    (hB : B = Subalgebra.centralizer ℚ (insert i (ρ '' U))) (n : ∀ a ∈ B, (∀ c ∈ B, (a * c).trace = 0) → a = 0)
    {π : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ} (p : ∀ T, (T ∈ Γ.matrix → π T ∈ Γ.matrix) ∧
      (∀ x ∈ U, π T * ρ x = ρ x * π T) ∧ ∀ ψ, (∀ x ∈ U, ψ * ρ x = ρ x * ψ) → (ψ * π T).trace = (ψ * T).trace) :
    ∃ b b' : ι × ι → Matrix ι ι ℚ, IsTraceDualFrame B.toSubmodule b b' ∧ ∀ j, b j ∈ Γ.matrix ∧ b' j ∈ Γ.matrix := by
  let E : Matrix ι ι ℚ →ₗ[ℚ] Matrix ι ι ℚ := ((2 : ℕ) : ℚ)⁻¹ • (π - LinearMap.mulLeft ℚ i ∘ₗ LinearMap.mulRight ℚ i ∘ₗ π)
  have e0 : ∀ T, E T = ((2 : ℕ) : ℚ)⁻¹ • (π T - i * (π T * i)) := fun _ => rfl
  have e1 : ∀ T, E T ∈ B := fun T => B.smul_mem (x := π T - i * (π T * i)) (by
    rw [hB]
    rintro a (e | ⟨x, e, rfl⟩)
    · rw [e, mul_sub, sub_mul, ← mul_assoc, ist_101, mul_assoc, mul_assoc, ist_101]; noncomm_ring
    · rw [mul_sub, sub_mul, ← mul_assoc, ← ite_101 x e, mul_assoc, mul_assoc, mul_assoc, ite_101 x e, ← mul_assoc (π T),
        (p T).2.1 x e, mul_assoc]) _
  have spe_100 : ∀ a ∈ B, ∀ T, (a * E T).trace = (a * T).trace := fun a o T => by
    rw [hB] at o
    have k := (p T).2.2 a fun x e => (o _ (.inr ⟨x, e, rfl⟩)).symm
    rw [e0, mul_smul_comm, trace_smul, mul_sub, trace_sub, ← mul_assoc, ← mul_assoc, trace_mul_comm _ i, ← mul_assoc,
      ← o i (.inl rfl), ← mul_assoc, ist_101, neg_one_mul, neg_mul, trace_neg, k, smul_eq_mul]
    push_cast; ring
  have specialize_integer_variables : ∀ a b, E (single a b 1) ∈ Γ.matrix := fun a b => by
    have k := (p (single a b 1)).1 fun s t => by
      rw [single_apply]; split_ifs; exacts [Γ.one_mem, Γ.zero_mem]
    exact smul_mem_subring_matrix u (sub_mem k (mul_mem polynomial_index_of_pair (mul_mem k polynomial_index_of_pair)))
  exact ⟨_, _, trace_dual_frame_matrix_units (A := B.toSubmodule) E e1 (fun a o => sub_eq_zero.1 (n _ (sub_mem (e1 a) o) fun c k => by
    rw [trace_mul_comm, mul_sub, trace_sub, spe_100 c k, sub_self])) spe_100, fun j => ⟨specialize_integer_variables _ _, specialize_integer_variables _ _⟩⟩

theorem mul_volume_ball_le_lintegral_of_circle_average {B : Subalgebra ℚ (Matrix ι ι ℚ)} {κ : Type} [Fintype κ] {b b' : κ → Matrix ι ι ℚ} (d : IsTraceDualFrame B.toSubmodule b b')
    {w : Matrix ι ι ℚ} (twm_100 : w ∈ B) (analytic_tensor_entry : ∀ a ∈ B, a * w = w * a) (invariant_period_coefficient : w * ∑ j, b j * b' j = 1) (γ₁ γ₂ : (Matrix ι ι ℚ)ˣ)
    (S φ : Matrix ι ι ℚ) (f : φ = ∑ j, γ₂.1 * b j * γ₂⁻¹.1 * S * (γ₁.1 * (b' j * w) * γ₁⁻¹.1)) :
    (∀ a ∈ B, φ * (γ₁.1 * a * γ₁⁻¹.1) = γ₂.1 * a * γ₂⁻¹.1 * φ) ∧
      (∀ ψ, (∀ a ∈ B, ψ * (γ₂.1 * a * γ₂⁻¹.1) = γ₁.1 * a * γ₁⁻¹.1 * ψ) → (ψ * φ).trace = (ψ * S).trace) ∧
      ∀ x₁ x₂, S * x₁ = x₂ * S → (∀ a ∈ B, γ₁.1 * a * γ₁⁻¹.1 * x₁ = x₁ * (γ₁.1 * a * γ₁⁻¹.1)) →
        (∀ a ∈ B, γ₂.1 * a * γ₂⁻¹.1 * x₂ = x₂ * (γ₂.1 * a * γ₂⁻¹.1)) → φ * x₁ = x₂ * φ := by
  have f' : φ = γ₂.1 * ((∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j) * w) * γ₁⁻¹.1 := by
    simp only [f, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  refine ⟨fun a o => ?_, fun ψ k => ?_, fun x₁ x₂ q c₁ c₂ => ?_⟩
  · have k := d.exists_common_valuation_denominator o (γ₂⁻¹.1 * S * γ₁.1)
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at k f'
    simp only [f', mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc a, k, ← mul_assoc w, ← analytic_tensor_entry a o]
    simp only [mul_assoc]
  · have s : ∀ a ∈ B, a * (γ₁⁻¹.1 * ψ * γ₂.1) = γ₁⁻¹.1 * ψ * γ₂.1 * a := fun a o => by
      have := congrArg (γ₁⁻¹.1 * · * γ₂.1) (k a o)
      simpa only [mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one] using this.symm
    have t := d.trace_sum_mul_of_commute (γ₂⁻¹.1 * S * γ₁.1) (w * (γ₁⁻¹.1 * ψ * γ₂.1)) fun a o => by
      rw [← mul_assoc, analytic_tensor_entry a o, mul_assoc, s a o, mul_assoc w]
    generalize ∑ j, b j * (γ₂⁻¹.1 * S * γ₁.1) * b' j = R at t f'
    calc _ = (ψ * γ₂.1 * (R * (w * γ₁⁻¹.1))).trace := by simp only [f', mul_assoc]
      _ = (R * (w * (γ₁⁻¹.1 * ψ * γ₂.1))).trace := by rw [trace_mul_comm]; simp only [mul_assoc]
      _ = (γ₂⁻¹.1 * (S * ψ * γ₂.1)).trace := by
        rw [t, s w twm_100, mul_assoc _ w, invariant_period_coefficient, mul_one]; simp only [mul_assoc, Units.mul_inv_cancel_left]
      _ = _ := by rw [trace_mul_comm, Units.mul_inv_cancel_right, trace_mul_comm]
  · rw [f, Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_assoc, c₁ _ (mul_mem (d.m' j).2 twm_100), ← mul_assoc, mul_assoc _ S, q, ← mul_assoc _ x₂, c₂ _ (d.m' j).1]
    simp only [mul_assoc]

abbrev lie_functional_bound (l : ℕ) [Fact l.Prime] : Subring ℚ := (PadicInt.subring l).comap (Rat.castHom ℚ_[l])
theorem inv_nat_mem_of_not_dvd {l : ℕ} [Fact l.Prime] {a : ℕ} (h : ¬l ∣ a) : (a : ℚ)⁻¹ ∈ lie_functional_bound l := by
  show ‖(((a : ℚ)⁻¹ : ℚ) : ℚ_[l])‖ ≤ 1
  rw [Rat.cast_inv, Rat.cast_natCast, norm_inv, Padic.norm_natCast_eq_one_iff.2
    ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 h), inv_one]
theorem exists_integral_matrix_scaling (k : Matrix ι ι ℚ) (u : ∀ a ≤ ∑ p : ι × ι, (k p.1 p.2).den, (a : ℚ)⁻¹ ∈ Γ) : k ∈ Γ.matrix := fun a b => by
  rw [← Rat.num_div_den (k a b), div_eq_mul_inv]
  exact Γ.mul_mem (intCast_mem _ _) (u _ (Finset.single_le_sum (f := fun p : ι × ι => (k p.1 p.2).den)
    (fun _ _ => Nat.zero_le _) (Finset.mem_univ (a, b))))

end finite_scale_index.ClosedProjectiveEmbedding.valuation_normalization_condition
