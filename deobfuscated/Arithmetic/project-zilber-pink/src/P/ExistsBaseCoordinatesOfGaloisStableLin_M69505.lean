import P.RationalBoxApproximation_M64158
import P.ExistsUniformValuationBoundOfIsAlgebra_M74127
set_option autoImplicit false
noncomputable section
namespace differential_continuity_condition.exists_graph_coordinates_intertwining
open Matrix SiegelGeometry
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

abbrev φ : upper_half_plane_relation g ℤ →+* upper_half_plane_relation g ℝ := (Int.castRingHom ℝ).mapMatrix
abbrev ψ : upper_half_plane_relation g ℚ →+* upper_half_plane_relation g ℝ := (Rat.castHom ℝ).mapMatrix
theorem projective_map_injective_1 : Function.Injective (φ (g := g)) := Matrix.map_injective (Int.cast_injective (α := ℝ))
theorem block_symplectic_form : φ (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext (i | i) (j | j) <;> simp [Matrix.J, Matrix.one_apply]
theorem m768693 (γ : GermExpressionBound g) : γ.1 * γ⁻¹.1 = 1 := congrArg Subtype.val (mul_inv_cancel γ)
theorem res_100 (γ : GermExpressionBound g) : γ⁻¹.1 * γ.1 = 1 := congrArg Subtype.val (inv_mul_cancel γ)

theorem trace_transpose_mul_pos_1 {n : Type} [Fintype n] [DecidableEq n] {P Q z : Matrix n n ℝ} (hP : P.PosDef) (hQ : Q.PosDef) (h : z ≠ 0) :
    0 < (zᵀ * P * z * Q).trace := by
  open scoped Kronecker in
  have := (hP.kronecker hQ).dotProduct_mulVec_pos (x := fun p => z p.1 p.2) fun e => h (Matrix.ext fun i j => congrFun e (i, j))
  have hs : ∀ i j, Q j i = Q i j := fun i j => by simpa using hQ.isHermitian.apply i j
  refine this.trans_eq ?_
  rw [Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc P, trace, star_trivial, dotProduct, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => congrArg (z i j * ·) ?_
  simp only [mulVec, dotProduct, Fintype.sum_prod_type_right, Matrix.mul_apply, kroneckerMap_apply, Finset.sum_mul]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [hs j b]; ring

theorem neg_symplectic_trace_pos_1 (l1 : coefficientNorm_1) {τ : WittCoordinateLift g} (hτ : τ ∈ exi_130 g) {z : upper_half_plane_relation g ℝ} (h : z * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * z) (h0 : z ≠ 0) :
    0 < -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ).trace := by
  obtain ⟨a1, -, a3, -⟩ := (l1 g).1 τ hτ
  have := trace_transpose_mul_pos_1 a3 a3.inv h0
  have blo_104 := J_squared (Fin g) ℝ
  rwa [Matrix.inv_eq_right_inv (B := -(complex_of_rooted_direction_system τ * J (Fin g) ℝ)) (by
    unfold finite_type_of_open_fiber_point; linear_combination (norm := noncomm_ring) J (Fin g) ℝ * a1 * J (Fin g) ℝ - blo_104),
    show zᵀ * finite_type_of_open_fiber_point τ * z * -(complex_of_rooted_direction_system τ * J (Fin g) ℝ) = -(zᵀ * J (Fin g) ℝ * z * J (Fin g) ℝ) by
      unfold finite_type_of_open_fiber_point
      linear_combination (norm := noncomm_ring) zᵀ * J (Fin g) ℝ * complex_of_rooted_direction_system τ * h * J (Fin g) ℝ
        + zᵀ * J (Fin g) ℝ * a1 * z * J (Fin g) ℝ, trace_neg] at this

theorem exists_base_coordinates_of_galois_stable_line (l1 : coefficientNorm_1) (pair_eq_code_of_equality : MatrixSubmoduleGeometry.fixed_subfield) {𝔥 : Lie g} {τ : WittCoordinateLift g} (h : SmallRangeSequence 𝔥 τ) {γ : GermExpressionBound g} (h4 : congruent_at_prime 4 γ.1 1) (hn : NormalizedWeightCoordinates 𝔥 (graph_coordinates γ)) (z : upper_half_plane_relation g ℤ)
    (hz : ∀ a ∈ 𝔥, φ z * ψ a = ψ a * φ z) : z * γ.1 = γ.1 * z := by
  have e1 : φ γ⁻¹.1 * φ γ.1 = 1 := by rw [← map_mul, res_100, map_one]
  have e2 : φ γ.1 * φ γ⁻¹.1 = 1 := by rw [← map_mul, m768693, map_one]
  let A : AddSubgroup (upper_half_plane_relation g ℤ) :=
    { carrier := {z | ∀ a ∈ 𝔥, φ z * ψ a = ψ a * φ z}
      add_mem' := fun a b τ h => by rw [map_add, add_mul, mul_add, a τ h, b τ h]
      zero_mem' := fun τ _ => by rw [map_zero, zero_mul, mul_zero]
      neg_mem' := fun a τ h => by rw [map_neg, neg_mul, mul_neg, a τ h] }
  have st : ∀ z ∈ A, γ⁻¹.1 * z * γ.1 ∈ A := fun z hz a ha => by
    obtain ⟨b, hb, e⟩ := hn a ha
    have e' : φ γ.1 * ψ a = ψ b * φ γ.1 := e
    have a1 := hz b hb
    rw [map_mul, map_mul]
    linear_combination (norm := noncomm_ring) φ γ⁻¹.1 * φ z * e' + φ γ⁻¹.1 * a1 * φ γ.1
      - φ γ⁻¹.1 * e' * φ γ⁻¹.1 * φ z * φ γ.1 - φ γ⁻¹.1 * ψ b * e2 * φ z * φ γ.1 + e1 * (ψ a * φ γ⁻¹.1 * φ z * φ γ.1)
  let B : A →+ A →+ ℤ := AddMonoidHom.mk' (fun x => AddMonoidHom.mk'
    (fun y => -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace) fun a b => by
      rw [AddSubgroup.coe_add, mul_add, add_mul, trace_add, neg_add])
    fun a b => AddMonoidHom.ext fun y => by
      show -((a.1 + b.1)ᵀ * _ * _ * _).trace = -(a.1ᵀ * _ * _ * _).trace + -(b.1ᵀ * _ * _ * _).trace
      rw [transpose_add, add_mul, add_mul, add_mul, trace_add, neg_add]
  have hB : ∀ x y, B x y = -(x.1ᵀ * J (Fin g) ℤ * y.1 * J (Fin g) ℤ).trace := fun _ _ => rfl
  have key := pair_eq_code_of_equality A B (fun z => ⟨_, st z.1 z.2⟩) (fun a b => ?_) (fun a ha => ?_) (fun a b => ?_) (fun a => ?_) ⟨z, hz⟩
  · have := congrArg (γ.1 * ·) (congrArg Subtype.val key)
    simpa only [← mul_assoc, m768693, one_mul] using this
  · rw [hB, hB, ← trace_transpose]
    simp only [transpose_mul, transpose_transpose, J_transpose, neg_mul, mul_neg, neg_neg]
    rw [trace_mul_comm]
    simp only [mul_assoc]
  · have c : φ a.1 * complex_of_rooted_direction_system τ = complex_of_rooted_direction_system τ * φ a.1 := sub_eq_zero.1 ((Submodule.span_le
      (p := LinearMap.ker (LinearMap.mulLeft ℝ (φ a.1) - LinearMap.mulRight ℝ (φ a.1)))).2
      (by rintro _ ⟨b, hb, rfl⟩; exact sub_eq_zero.2 (a.2 b hb)) h.2.2)
    have := neg_symplectic_trace_pos_1 l1 h.1 c fun e => ha (Subtype.ext (projective_map_injective_1 (e.trans (map_zero φ).symm)))
    rw [← block_symplectic_form, show (φ a.1)ᵀ = φ a.1ᵀ from rfl, ← map_mul, ← map_mul, ← map_mul] at this
    have e : (φ (a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ)).trace = ((a.1ᵀ * J (Fin g) ℤ * a.1 * J (Fin g) ℤ).trace : ℤ) :=
      (AddMonoidHom.map_trace (Int.castRingHom ℝ) _).symm
    rw [e] at this
    rw [hB]
    exact_mod_cast this
  · have s1 := SymplecticGroup.mem_iff'.1 γ⁻¹.2
    have s2 := SymplecticGroup.mem_iff.1 γ.2
    rw [hB, hB, show (γ⁻¹.1 * a.1 * γ.1)ᵀ * J (Fin g) ℤ * (γ⁻¹.1 * b.1 * γ.1) * J (Fin g) ℤ =
      γ.1ᵀ * (a.1ᵀ * (γ⁻¹.1ᵀ * J (Fin g) ℤ * γ⁻¹.1) * b.1 * (γ.1 * J (Fin g) ℤ)) by
        simp only [transpose_mul, mul_assoc], s1, trace_mul_comm, mul_assoc _ (γ.1 * _), s2]
  · choose w hw using h4
    have e : γ.1 - 1 = 4 • Matrix.of w := Matrix.ext fun i j => (hw i j).trans (nsmul_eq_mul 4 _).symm
    have spe_100 : γ⁻¹.1 * a.1 * γ.1 - a.1 = 4 • (γ⁻¹.1 * (a.1 * Matrix.of w - Matrix.of w * a.1)) := by
      rw [← mul_smul_comm, smul_sub, ← mul_smul_comm, ← smul_mul_assoc, ← e]
      linear_combination (norm := noncomm_ring) res_100 γ * a.1
    refine ⟨⟨_, fun b hb => ?_⟩, Subtype.ext spe_100⟩
    have := A.sub_mem (st a.1 a.2) a.2 b hb
    rw [spe_100, map_nsmul, smul_mul_assoc, mul_smul_comm] at this
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ] at this
    exact smul_right_injective _ (by norm_num) this

section
variable (l : ℝ →ₗ[ℚ] ℚ)
theorem map_rat_transpose_mul (a : upper_half_plane_relation g ℚ) (y : upper_half_plane_relation g ℝ) : (ψ a * y).map l = a * y.map l := by
  ext i j
  simp [Matrix.mul_apply, ← Rat.smul_def]
theorem map_mul_rat_cast (a : upper_half_plane_relation g ℚ) (y : upper_half_plane_relation g ℝ) : (y * ψ a).map l = y.map l * a := by
  ext i j
  simp only [Matrix.map_apply, Matrix.mul_apply, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mul_comm, mul_comm (l _)]
  exact (congrArg l (Rat.smul_def _ _).symm).trans (map_smul l _ _)
end
theorem matrix_ext_rat_linear {y z : upper_half_plane_relation g ℝ} (h : ∀ l : ℝ →ₗ[ℚ] ℚ, y.map l = z.map l) : y = z := Matrix.ext fun i j =>
  sub_eq_zero.1 ((Module.forall_dual_apply_eq_zero_iff ℚ _).1 fun l => by
    rw [map_sub, sub_eq_zero]; exact congrFun (congrFun (h l) i) j)
theorem exists_common_matrix_denominator {ι : Type} [Finite ι] (x : ι → upper_half_plane_relation g ℚ) : ∃ d : ℕ, 0 < d ∧ ∀ i, ∃ z, exists_derivation_over_algebraic_extension z = (d : ℚ) • x i := by
  haveI := Fintype.ofFinite ι
  refine ⟨∏ p : ι × power_series_order_ideal g × power_series_order_ideal g, (x p.1 p.2.1 p.2.2).den, Finset.prod_pos fun _ _ => Rat.den_pos _, fun i => ?_⟩
  choose c hc using fun a b => Finset.dvd_prod_of_mem (fun p : ι × power_series_order_ideal g × power_series_order_ideal g => (x p.1 p.2.1 p.2.2).den)
    (Finset.mem_univ (i, a, b))
  refine ⟨Matrix.of fun a b => c a b * (x i a b).num, Matrix.ext fun a b => ?_⟩
  rw [hc a b, Matrix.smul_apply, smul_eq_mul, Nat.cast_mul, mul_right_comm, Rat.den_mul_eq_num, mul_comm]
  simp [exists_derivation_over_algebraic_extension]
theorem psi_lift_eq_phi (z : upper_half_plane_relation g ℤ) : ψ (exists_derivation_over_algebraic_extension z) = φ z := by ext i j; simp [exists_derivation_over_algebraic_extension]
theorem map_algebraic_smul (q : ℚ) (a : upper_half_plane_relation g ℚ) : ψ (q • a) = q • ψ a := by ext i j; simp [Rat.smul_def]

theorem statement_proved_2 (level_ne_one : coefficientNorm_1) (pair_eq_code_of_equality : MatrixSubmoduleGeometry.fixed_subfield) : differential_continuity_condition.exists_graph_coordinates_intertwining := by
  classical
  intro g 𝔥 τ h u hu hn
  have hd : IsUnit u.det := SymplecticGroup.symplectic_det hu
  have u1 := mul_nonsing_inv u hd
  have mem_subfield_of_algebraic_sequence := nonsing_inv_mul u hd
  obtain ⟨l, hl⟩ := Module.Projective.exists_dual_eq_one ℚ (one_ne_zero (α := ℝ))
  have l1 : (1 : upper_half_plane_relation g ℝ).map l = 1 := Matrix.map_one _ (map_zero l) hl
  let F : upper_half_plane_relation g ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ :=
    { toFun := fun y => (u * ψ y * u⁻¹).map l
      map_add' := fun a b => by rw [map_add, mul_add, add_mul, Matrix.map_add _ (map_add l)]
      map_smul' := fun q a => by rw [map_algebraic_smul, mul_smul_comm, smul_mul_assoc, Matrix.map_smul _ _ (map_smul l q)]; rfl }
  obtain ⟨d, d0, hd'⟩ := exists_common_matrix_denominator fun p : power_series_order_ideal g × power_series_order_ideal g => F (single p.1 p.2 1)
  choose e he using hd'
  refine ⟨4 * d, by positivity, fun δ hδ h_le_1979 => ?_⟩
  have c1 : ∀ z : upper_half_plane_relation g ℝ, (∀ a ∈ 𝔥, z * ψ a = ψ a * z) → z * ψ (exists_derivation_over_algebraic_extension δ.1) = ψ (exists_derivation_over_algebraic_extension δ.1) * z := fun z hz => matrix_ext_rat_linear fun m => by
    obtain ⟨D, padic_field_derivation, hD⟩ := exists_common_matrix_denominator fun _ : Unit => z.map m
    obtain ⟨x, hx⟩ := hD ()
    have a1 := exists_base_coordinates_of_galois_stable_line level_ne_one pair_eq_code_of_equality h (fun i j => (Int.natCast_dvd_natCast.2 (dvd_mul_right 4 d)).trans (hδ i j)) h_le_1979 x fun a ha => by
      rw [← psi_lift_eq_phi, ← map_mul, ← map_mul, hx, smul_mul_assoc, mul_smul_comm, ← map_rat_transpose_mul, ← map_mul_rat_cast, hz a ha]
    have a2 := congrArg (Int.castRingHom ℚ).mapMatrix a1
    rw [map_mul, map_mul] at a2
    have a3 : exists_derivation_over_algebraic_extension x * exists_derivation_over_algebraic_extension δ.1 = exists_derivation_over_algebraic_extension δ.1 * exists_derivation_over_algebraic_extension x := a2
    rw [hx, smul_mul_assoc, mul_smul_comm] at a3
    rw [map_rat_transpose_mul, map_mul_rat_cast]
    exact smul_right_injective _ (Nat.cast_ne_zero.2 padic_field_derivation.ne') a3
  have c2 : u * ψ (exists_derivation_over_algebraic_extension δ.1) = ψ (F (exists_derivation_over_algebraic_extension δ.1)) * u := matrix_ext_rat_linear fun m => by
    have a1 := c1 (u⁻¹ * ψ (u.map m)) fun a ha => by
      obtain ⟨b, -, e⟩ := hn a ha
      have e' : u * ψ a = ψ b * u := e
      have e2 : ψ (u.map m) * ψ a = ψ b * ψ (u.map m) := by rw [← map_mul, ← map_mul, ← map_rat_transpose_mul, ← map_mul_rat_cast, e']
      linear_combination (norm := noncomm_ring) u⁻¹ * e2 - u⁻¹ * e' * u⁻¹ * ψ (u.map m)
        - u⁻¹ * ψ b * u1 * ψ (u.map m) + mem_subfield_of_algebraic_sequence * (ψ a * u⁻¹ * ψ (u.map m))
    have a2 : 1 * ψ (u.map m * exists_derivation_over_algebraic_extension δ.1) = u * ψ (exists_derivation_over_algebraic_extension δ.1) * u⁻¹ * ψ (u.map m) := by
      rw [map_mul]
      linear_combination (norm := noncomm_ring) u * a1 - u1 * (ψ (u.map m) * ψ (exists_derivation_over_algebraic_extension δ.1))
    have a3 := congrArg (·.map l) a2
    simp only [map_mul_rat_cast, l1] at a3
    rw [map_rat_transpose_mul, map_mul_rat_cast, ← one_mul (u.map m * _)]
    exact a3
  choose w hw using hδ
  have curve_point_vanishing_of_fiber_hypotheses : F (exists_derivation_over_algebraic_extension δ.1) = exists_derivation_over_algebraic_extension (1 + ∑ p : power_series_order_ideal g × power_series_order_ideal g, (4 * w p.1 p.2) • e p) := by
    have a1 : exists_derivation_over_algebraic_extension δ.1 = 1 + ∑ p : power_series_order_ideal g × power_series_order_ideal g, (4 * w p.1 p.2) • (d : ℚ) • single p.1 p.2 (1 : ℚ) := by
      rw [← sub_eq_iff_eq_add', matrix_eq_sum_single (exists_derivation_over_algebraic_extension δ.1 - 1), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      have := congrArg (Int.cast : ℤ → ℚ) (hw i j)
      rw [smul_single, smul_single]
      refine congrArg _ (Eq.trans ?_ (this.trans ?_))
      · simp [exists_derivation_over_algebraic_extension, Matrix.one_apply]
      · simp only [zsmul_eq_mul, smul_eq_mul]
        push_cast
        ring
    have a2 : F 1 = 1 := by
      change (u * ψ 1 * u⁻¹).map l = 1
      rw [map_one, mul_one, u1, l1]
    rw [a1, map_add, map_sum, a2]
    refine Eq.symm ((map_add (Int.castRingHom ℚ).mapMatrix _ _).trans ?_)
    rw [map_one, map_sum]
    exact congrArg _ (Finset.sum_congr rfl fun p _ => by rw [map_zsmul, map_zsmul, map_smul, ← he]; rfl)
  rw [curve_point_vanishing_of_fiber_hypotheses, psi_lift_eq_phi, psi_lift_eq_phi] at c2
  generalize 1 + ∑ p : power_series_order_ideal g × power_series_order_ideal g, (4 * w p.1 p.2) • e p = x at c2
  refine ⟨⟨x, SymplecticGroup.mem_iff.2 (projective_map_injective_1 ?_)⟩, c2⟩
  have s1 := SymplecticGroup.mem_iff.1 hu
  have s2 := congrArg φ (SymplecticGroup.mem_iff.1 δ.2)
  have mul_vec_eq_zero_of_det_ne_zero := congrArg transpose c2
  rw [transpose_mul, transpose_mul] at mul_vec_eq_zero_of_det_ne_zero
  rw [map_mul, map_mul, block_symplectic_form, show φ δ.1ᵀ = (φ δ.1)ᵀ from rfl] at s2
  rw [map_mul, map_mul, block_symplectic_form, show φ xᵀ = (φ x)ᵀ from rfl]
  linear_combination (norm := noncomm_ring) -(φ x * s1 * (φ x)ᵀ) - c2 * (J (Fin g) ℝ * uᵀ * (φ x)ᵀ)
    - u * φ δ.1 * J (Fin g) ℝ * mul_vec_eq_zero_of_det_ne_zero + u * s2 * uᵀ + s1
end differential_continuity_condition.exists_graph_coordinates_intertwining
