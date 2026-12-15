import P.ExistsIntegralAdjointSeparator_M70851

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.fib_100.coordinate_neighborhood
open Matrix Sym_100.B
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal GermExpressionBound PlaceSpecialization exi_130 complex_of_rooted_direction_system exists_derivation_over_algebraic_extension toR congruent_at_prime coefficientNorm_1 nondegenerate_matrix_conditions exponential_coordinate_list)
variable {g n : ℕ} {b : Fin n → upper_half_plane_relation g ℤ}
theorem exists_integral_bracket_of_matrix_basis (inj : Function.Injective (commute_or_bounded_common_multiple ℤ b)) (sp : ∀ i, PlaceSpecialization (b i)) (lie_bracket_intertwining : ∀ A, PlaceSpecialization A → ∃ a, commute_or_bounded_common_multiple ℤ b a = A) : ∃ L, IntegralLieBracketBasis L b := by
  choose c hc using fun i j => lie_bracket_intertwining (b i * b j - b j * b i) (commutator_mem_chart (sp i) (sp j))
  have z : ∀ x, commute_or_bounded_common_multiple ℤ b x = ∑ i, x i • b i := fun _ => rfl
  have k : ∀ i x, commute_or_bounded_common_multiple ℤ b ((of fun k j => c i j k) *ᵥ x) = b i * commute_or_bounded_common_multiple ℤ b x - commute_or_bounded_common_multiple ℤ b x * b i := fun i x => by
    rw [show (of fun k j => c i j k) *ᵥ x = ∑ j, x j • c i j from funext fun k => by
      simp [mulVec, dotProduct, Finset.sum_apply, mul_comm], map_sum, z x, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [map_smul, hc, smul_sub, mul_smul_comm, smul_mul_assoc]
  refine ⟨⟨fun i => of fun k j => c i j k, fun i j k => congrFun (inj (a₁ := c i j) (a₂ := -c j i) (by
    rw [map_neg, hc, hc, neg_sub])) k, fun i j => exists_complex_absolute_value fun x => inj ?_⟩, inj, sp, lie_bracket_intertwining, fun i j => (hc i j).symm⟩
  rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, map_sub, k, k, k, k, sum_mulVec, map_sum]
  simp only [smul_mulVec, map_smul, k, smul_sub, Finset.sum_sub_distrib, ← smul_mul_assoc, ← Finset.sum_mul, of_apply]
  simp only [smul_mul_assoc]
  simp only [← mul_smul_comm, ← Finset.mul_sum]
  rw [← z (c i j), hc]
  noncomm_ring
theorem exists_analytic_presentation_of_integral_bracket (l1 : coefficientNorm_1) (exists_affine_fourth_power_repr : exponential_coordinate_list) (pt : Sym_100.etale_solution_specialization_lift) (on : Sym_100.local_automorphism_compatibility_criterion) {L : IntegralLieBracket n} (h : IntegralLieBracketBasis L b) : ∃ y m π, hypersurface_coordinate_condition ⟨n, L, y, m⟩ (commute_or_bounded_common_multiple ℚ b) π := by
  have p0 : ∀ τ, ∃ x, τ ∈ exi_130 g → complex_of_rooted_direction_system τ = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b x := fun τ => by
    by_cases t : τ ∈ exi_130 g
    · obtain ⟨x, hx⟩ := h.exists_specialization_preimage ((l1 g).1 τ t).2.1
      exact ⟨(2 : ℝ)⁻¹ • x, fun _ => by rw [map_smul, hx, smul_inv_smul₀ two_ne_zero]⟩
    · exact ⟨0, fun u => absurd u t⟩
  choose π hπ using p0
  obtain ⟨τ₀, t₀⟩ := (l1 g).2.2.2
  let c : Sym_100.SeparatingFormFamily L (π τ₀) g 0 := ⟨fun i => exists_derivation_over_algebraic_extension (b i), Fin.elim0, Fin.elim0, τ₀,
    Fintype.linearIndependent_iff.2 fun x e => congrFun (h.common_multiple_map_injective (R := ℚ) (a₁ := x) (a₂ := 0) (e.trans (map_zero _).symm)),
    fun i j => by
      have := congrArg (Int.castRingHom ℚ).mapMatrix (h.lie i j)
      rw [map_sub, map_mul, map_mul, map_sum] at this
      exact this.trans (Finset.sum_congr rfl fun k _ => (map_zsmul _ _ _).trans (Int.cast_smul_eq_zsmul ℚ _ _).symm),
    fun i => finite_span_of_bounded_images (Int.castRingHom ℚ) (h.sp i), fun k => k.elim0, fun k => k.elim0, t₀, (((l1 g).1 _ t₀).2.2.2.2 _).2 (by
      rw [Fin.sum_univ_zero, add_zero, hπ _ t₀, fixed_pair_count]; simp only [map_rat_cast_int_matrix])⟩
  have io : ∀ x, c.mul_vec_mem_ideal x = (2 : ℝ) • commute_or_bounded_common_multiple ℝ b x := fun x => by
    rw [translation_cocycle_identity, residue_element_eq_sum, Fin.sum_univ_zero, add_zero, coordinate_map_eq_sum, fixed_pair_count]; simp only [c, map_rat_cast_int_matrix]
  have exists_invariant_of_bounded_degree : ∀ τ ∈ exi_130 g, c.LocalAutomorphismCompatibility τ (π τ) := fun τ t => local_automorphism_compatibility_of_eq c l1 t ((hπ τ t).trans (io _).symm)
  have o := exists_invariant_of_bounded_degree _ t₀
  have m : π τ₀ ∈ homogeneous_system_of_integral_extension L := open Sym_100.SymplecticSubspaces in
    ⟨mem_of_coordinate_extension c (local_matrix_sq_neg_one l1 o), .of_dotProduct_mulVec_pos (norm_pairing_le_of_orthogonal scaled_mul_mem_filtration_transpose (ad_skew_adjoint_1 _)) fun y frame_residual => by
      rw [star_trivial, neg_mulVec, dotProduct_neg, ← mulVec_mulVec, dot_killing_mul_vec_eq_trace_2, ← trace_neg, ← mul_neg]
      refine trace_transpose_mul_pos_1 (neg_intertwiner_pos_def l1 exists_affine_fourth_power_repr o) ?_ fun e => frame_residual (h.common_multiple_map_injective ((ad_annihilates_of_nilpotent_projection (h.integral_matrix_over_ring y) fun u _ => ?_).trans (map_zero _).symm))
      · have a := adjoint_skew_identity c y
        have b := matrix_transform_intertwines c (local_matrix_sq_neg_one l1 o) y
        change _ = _ * -ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L _ *ᵥ y)
        generalize ad L ℝ (exists_rational_intertwiner_of_weight_vanishing L _ *ᵥ y) = E at *
        generalize exists_rational_intertwiner_of_weight_vanishing L _ = θ at *
        linear_combination (norm := noncomm_ring) aeval_mem_span_of_quotient_span c ℝ * b - a * θ
      · obtain ⟨x, hx⟩ := h.exists_specialization_preimage (pair_place_specialization u u)
        rw [← hx, ← h.exists_integral_commutator_expansion, e, zero_mulVec, map_zero]⟩
  refine ⟨_, m, π, h.common_multiple_map_injective, fun A => ⟨h.exists_specialization_preimage, fun ⟨x, e⟩ => e ▸ h.integral_matrix_over_ring x⟩,
    fun a => ⟨fun ⟨c, e⟩ => ⟨_, e ▸ (rational_coordinate_cast c).symm⟩, fun ⟨B, e⟩ => ?_⟩, h.exists_integral_commutator_expansion,
    ⟨fun τ t => Sym_100.SymplecticSubspaces.mem_substitution_of_local_compatibility pt m (exists_invariant_of_bounded_degree τ t), fun τ t τ' t' e => (l1 g).2.1 t t' (by rw [hπ τ t, hπ τ' t', e]), fun x hx => ?_⟩,
    fun τ t => (hπ τ t).trans (by simp only [linear_combination_single_one, toR, map_rat_cast_int_matrix]; rfl)⟩
  · obtain ⟨c, rfl⟩ := h.lie_bracket_intertwining B (theta_level_comparison (e ▸ h.integral_matrix_over_ring a))
    exact ⟨c, h.common_multiple_map_injective (e.trans (rational_coordinate_cast c))⟩
  · obtain ⟨τ, o⟩ := on g n 0 L _ c m x hx
    exact ⟨τ, o.1.1, mul_vec_injective c ((exists_invariant_of_bounded_degree τ o.1.1).2.symm.trans o.2)⟩
theorem nat_abs_matrix_mul_le {A B : upper_half_plane_relation g ℤ} {a c : ℕ} (h : ∀ p q, (A p q).natAbs ≤ a) (k : ∀ p q, (B p q).natAbs ≤ c) (p q) :
    ((A * B) p q).natAbs ≤ (g + g) * (a * c) := by
  rw [mul_apply]
  exact (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun r _ =>
    (Int.natAbs_mul _ _).trans_le (Nat.mul_le_mul (h p r) (k r q))).trans_eq (by simp))
theorem exists_bounded_symplectic_lie_basis (g : ℕ) : ∃ n ≤ (g + g) * (g + g), ∃ (L : IntegralLieBracket n) (b : Fin n → upper_half_plane_relation g ℤ), IntegralLieBracketBasis L b ∧ (∀ i p q, (b i p q).natAbs ≤ g + g) ∧
    ∀ i k j, (L.c i k j).natAbs ≤ 2 * (g + g) ^ 4 := by
  classical
  have j := J_squared (Fin g) ℤ
  let e := Fintype.equivFin (Sym2 (power_series_order_ideal g))
  let S := fun x : Fin _ → ℤ => (of fun p q => x (e s(p, q)) : upper_half_plane_relation g ℤ)
  let b := fun i => -(S (Pi.single i 1) * J (Fin g) ℤ)
  have r : ∀ x, commute_or_bounded_common_multiple ℤ b x = -(S x * J (Fin g) ℤ) := fun x => by
    rw [show S x = ∑ i, x i • S (Pi.single i 1) from Matrix.ext fun p q => by simp [S, Matrix.sum_apply, Pi.single_apply],
      Finset.sum_mul, ← Finset.sum_neg_distrib, show commute_or_bounded_common_multiple ℤ b x = ∑ i, x i • b i from rfl]
    simp only [b, smul_mul_assoc, smul_neg]
  have k : ∀ i, ∃ p q, ∀ x, x i = (commute_or_bounded_common_multiple ℤ b x * J (Fin g) ℤ) p q := e.surjective.forall.2 (Sym2.ind fun p q => ⟨p, q, fun x => by
    rw [r, neg_mul, mul_assoc, j, mul_neg, neg_neg, mul_one]; rfl⟩)
  obtain ⟨L, h⟩ := exists_integral_bracket_of_matrix_basis (b := b) (fun x y u => funext fun i => let ⟨_, _, k⟩ := k i; by rw [k x, k y, u]) (fun i => by
    have s : (S (Pi.single i 1))ᵀ = S (Pi.single i 1) := Matrix.ext fun p q => congrArg (fun k => (Pi.single i 1 : _ → ℤ) (e k)) Sym2.eq_swap
    simp [b, PlaceSpecialization, s, J_transpose, mul_assoc]) fun A a => by
      have s : (A * J (Fin g) ℤ)ᵀ = A * J (Fin g) ℤ := by
        rw [transpose_mul, J_transpose]
        rw [PlaceSpecialization] at a
        linear_combination (norm := noncomm_ring) J (Fin g) ℤ * a * J (Fin g) ℤ - J (Fin g) ℤ * Aᵀ * j - j * (A * J (Fin g) ℤ)
      obtain ⟨x, u⟩ : ∃ x, S x = A * J (Fin g) ℤ := ⟨fun i => Sym2.lift ⟨A * J (Fin g) ℤ, fun p q => congrFun₂ s q p⟩ (e.symm i),
        Matrix.ext fun p q => congrArg (Sym2.lift _) (e.symm_apply_apply s(p, q))⟩
      exact ⟨x, by rw [r, u, mul_assoc, j, mul_neg, neg_neg, mul_one]⟩
  have u : ∀ p q, (J (Fin g) ℤ p q).natAbs ≤ 1 := by rintro (p | p) (q | q) <;> simp [J, one_apply] <;> split_ifs <;> simp
  have v : ∀ i p q, (b i p q).natAbs ≤ g + g := fun i p q => (Int.natAbs_neg _).trans_le ((nat_abs_matrix_mul_le (a := 1) (fun p q => by
    simp only [S, of_apply, Pi.single_apply]; split_ifs <;> simp) u p q).trans_eq (mul_one _))
  refine ⟨_, (Fintype.card_le_of_surjective (fun p : power_series_order_ideal g × power_series_order_ideal g => s(p.1, p.2)) (Sym2.ind fun p q => ⟨(p, q), rfl⟩)).trans_eq (by simp),
    L, b, h, v, fun i l j => ?_⟩
  obtain ⟨p, q, k⟩ := k l
  rw [k fun l => L.c i l j, show commute_or_bounded_common_multiple ℤ b _ = _ from (h.lie i j).symm]
  exact (nat_abs_matrix_mul_le (fun p q => (Int.natAbs_sub_le _ _).trans (add_le_add (nat_abs_matrix_mul_le (v i) (v j) p q) (nat_abs_matrix_mul_le (v j) (v i) p q))) u p q).trans_eq (by ring)
end finite_scale_index.fib_100.coordinate_neighborhood
