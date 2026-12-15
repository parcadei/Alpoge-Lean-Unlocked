import P.MapAevalEqZeroOfKerLe_M55800

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.ClosedProjectiveEmbedding
open Matrix BinaryPolynomial_1 Polynomial
open SiegelGeometry (upper_half_plane_relation WittCoordinateLift power_series_order_ideal complex_of_rooted_direction_system finite_type_of_open_fiber_point exi_130)
variable {D : IsHypersurfacePresentation} {g : ℕ} {y : complex_coordinate_condition D.n ℝ} {U : RootCorootAxioms D.n} {ρ : complex_coordinate_condition D.n ℚ →ₗ[ℚ] upper_half_plane_relation g ℚ} {τ : WittCoordinateLift g} {i : upper_half_plane_relation g ℚ}
  {c c₁ c₂ c₃ : RationalAndLocalMatrixData y U ρ i}

theorem algebraic_adjoin_of_dimension_gap (finite_evaluation_model : period_lattice_shift_condition) (h : PeriodIsogenyData y U ρ τ i) (z : HermitianLieRepresentation U ρ τ i) (c : RationalAndLocalMatrixData y U ρ i) : ∃ α : local_transform_compatibility U ρ i ≃ₐ[ℚ] local_transform_compatibility U ρ i,
    ∀ x (m : x ∈ U), c.γ.1 * (α ⟨ρ x, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩).1 * c.γ⁻¹.1 = c.ρ' x := by
  obtain ⟨α, a1, a2, a3, le_one_sub_inv_mul⟩ := (finite_evaluation_model D g).choose_spec y U ρ τ i h c.ρ' c.τ _ c.re (by
    simp only [mul_assoc, Units.inv_mul_cancel_left]
    rw [← mul_assoc i, h.im.1, neg_mul, one_mul, mul_neg, Units.mul_inv]) (c.adjoint_commutator_estimate (PeriodIsogenyData.mem_period_index_set h))
  obtain ⟨_, _, d⟩ := z.dA
  let a := (matrix_conj_alg_hom _ _ c.γ.mul_inv c.γ.inv_mul).comp (AlgHom.ofLinearMap (α ∘ₗ (local_transform_compatibility U ρ i).val.toLinearMap) a1
    fun a b => le_one_sub_inv_mul _ a.2 _ b.2)
  have e : ∀ x, a x = c.γ⁻¹.1 * α x * c.γ.1 := fun _ => rfl
  have e1 : a ⟨i, Algebra.subset_adjoin (.inl rfl)⟩ = i := by
    simp only [e, a2, mul_assoc, Units.inv_mul_cancel_left, Units.inv_mul, mul_one]
  have m : ∀ x, a x ∈ local_transform_compatibility U ρ i := fun x => ((Algebra.adjoin_adjoin_coe_preimage (R := ℚ)).ge.trans (Algebra.adjoin_le
    (S := (local_transform_compatibility U ρ i).comap a) (by
      rintro ⟨j, p⟩ (q | ⟨x, m, rfl⟩)
      · cases show j = i from q
        exact (congrArg (· ∈ local_transform_compatibility U ρ i) e1).mpr p
      change c.γ⁻¹.1 * α (ρ x) * c.γ.1 ∈ local_transform_compatibility U ρ i
      refine d.bounded_polynomial_projection fun b q => (intertwine_conj_iff c.γ c.γ b _ _).1 ?_ |>.symm
      simpa only [a3 x m, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] using
        c.adjoint_commutator_estimate (fun _ p => q _ (Algebra.subset_adjoin p)) x m))) trivial
  have s : Function.Surjective (a.codRestrict _ m) := fun x => by
    let W := Units.map (skew_adjoint_of_hermitian_contraction (ι := power_series_order_ideal g) ℚ_[2]).toMonoidHom c.γ⁻¹ * c.V 2
    have := Algebra.adjoin_le (S := (extend_rational_matrix_algebra ℚ_[2] a.range).comap (matrix_conj_alg_hom _ _ W.inv_mul W.mul_inv)) (Set.image_subset_iff.2 fun _ =>
      map_adjoin_mem_subalgebra (by
        refine Set.forall_mem_insert.2 ⟨?_, Set.forall_mem_image.2 fun x m => ?_⟩
        · exact Algebra.subset_adjoin ⟨_, ⟨_, e1⟩, (Units.eq_mul_inv_iff_mul_eq W).2 (z.pow_mul_mem_of_span_mul_le.1 (c.transport_cartan_weight z).1 _ (PeriodIsogenyData.mem_period_index_set h)).symm⟩
        have p := c.level_coordinate_comparison 2 _ (Submodule.subset_span ⟨x, m, rfl⟩)
        have := mul_mem_evaluation_subspace_1 (ρ := c.ρ') (K := ℚ_[2]) (S := (extend_rational_matrix_algebra ℚ_[2] a.range).toSubmodule.comap (LinearMap.mulLeftRight ℚ_[2]
          (skew_adjoint_of_hermitian_contraction ℚ_[2] c.γ⁻¹.1, skew_adjoint_of_hermitian_contraction ℚ_[2] c.γ.1))) (fun x m => Algebra.subset_adjoin ⟨_, ⟨⟨_, Algebra.subset_adjoin (.inr ⟨x, m, rfl⟩)⟩,
            rfl⟩, show skew_adjoint_of_hermitian_contraction ℚ_[2] (c.γ⁻¹.1 * α (ρ x) * c.γ.1) = skew_adjoint_of_hermitian_contraction _ c.γ⁻¹.1 * skew_adjoint_of_hermitian_contraction ℚ_[2] (c.ρ' x) * skew_adjoint_of_hermitian_contraction _ c.γ.1 by
              rw [a3 x m, map_mul, map_mul]⟩) _ p.1.1
        rw [(Units.eq_mul_inv_iff_mul_eq _).2 p.2.symm, matrix_extension_rat_cast] at this
        exact (congrArg (· ∈ extend_rational_matrix_algebra ℚ_[2] a.range) (show _ * (_ * _ * _) * _ = _ * _ * _ * (_ * _) by
          simp only [mul_assoc]; rfl)).mp this))
      (mul_mem (mul_mem (c.transport_cartan_weight z).2 (Algebra.subset_adjoin ⟨_, x.2, rfl⟩)) (c.transport_cartan_weight z).1)
    replace this : W.1 * (W⁻¹.1 * skew_adjoint_of_hermitian_contraction _ x.1 * W.1) * W⁻¹.1 ∈ extend_rational_matrix_algebra ℚ_[2] a.range := this
    simp only [mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one] at this
    obtain ⟨f, k⟩ := (Algebra.linearMap ℚ ℚ_[2]).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 Rat.cast_injective)
    exact (span_iff_linear_projections_mem.1 ((scalar_extension_eq_span_image _).le this) f).imp fun _ p => Subtype.ext (p.trans (Matrix.ext fun _ _ => LinearMap.congr_fun k _))
  exact ⟨.ofBijective _ ⟨(LinearMap.injective_iff_surjective (f := (a.codRestrict _ m).toLinearMap)).2 s, s⟩, fun x p =>
    show _ * (_ * α (ρ x) * _) * _ = _ by
      simp only [a3 x p, mul_assoc, Units.mul_inv_cancel_left, Units.mul_inv, mul_one]⟩

theorem exists_unit_intertwiner (finite_evaluation_model : period_lattice_shift_condition) : uniform_coordinate_property fun {_ g} y U ρ τ i c => PeriodIsogenyData y U ρ τ i → HermitianLieRepresentation U ρ τ i → ∃ f : RationalAndLocalMatrixData y U ρ i → Fin c,
    ∀ c₁ c₂, f c₁ = f c₂ → ∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra c₁ c₂ φ.1 := fun D g => ⟨_, fun y U ρ τ i h z => by
  choose α hα using algebraic_adjoin_of_dimension_gap finite_evaluation_model h z
  obtain ⟨_, _, d⟩ := z.dA
  obtain ⟨π, k⟩ := ((local_transform_compatibility U ρ i).val.toLinearMap ∘ₗ (Subalgebra.center ℚ (local_transform_compatibility U ρ i)).val.toLinearMap
    ).exists_leftInverse_of_injective (LinearMap.ker_eq_bot.2 (Subtype.val_injective.comp Subtype.val_injective))
  have ce : ∀ {x : local_transform_compatibility U ρ i}, x ∈ Subalgebra.center ℚ (local_transform_compatibility U ρ i) ↔ ∀ a ∈ local_transform_compatibility U ρ i, a * x.1 = x.1 * a := by
    simp [Subalgebra.mem_center_iff, Subtype.ext_iff]
  obtain ⟨f, hf⟩ := exists_injective_labeling_on_growth_set (iterate_growth_pi fun p : power_series_order_ideal g × power_series_order_ideal g => growth_bounds_of_inj_on (T := fun x : local_transform_compatibility U ρ i => x ∈ Subalgebra.center ℚ _ ∧
    aeval x (π (single p.1 p.2 1)).1.1.charpoly = 0) (integral_family_over_fraction_field (S := (fun x => skew_adjoint_of_hermitian_contraction ℂ x.1) '' {x | _})
      (p := (π (single p.1 p.2 1)).1.1.charpoly.map (algebraMap ℚ ℂ)) (d := Fintype.card (power_series_order_ideal g)) (by
        rintro _ ⟨x, -, rfl⟩ _ ⟨y, q, rfl⟩
        exact SemiconjBy.map (ce.1 q.1 _ x.2) (skew_adjoint_of_hermitian_contraction ℂ)) (by
        rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
        rw [← map_sub, IsNilpotent.map_iff modulus_inj] at n
        exact congrArg _ (sub_eq_zero.1 (d.faithful_killing_representation (x - y).2 fun a m => (isNilpotent_trace_of_isNilpotent
          (Commute.isNilpotent_mul_right (ce.1 (sub_mem p.1 q.1) a m).symm n)).eq_zero)))
      ((charpoly_monic _).map _).ne_zero (natDegree_map_le.trans (charpoly_natDegree_eq_dim _).le) (by
        rintro _ ⟨x, p, rfl⟩
        exact (aeval_map_algebraMap ℂ _ _).trans ((aeval_algHom_apply ((skew_adjoint_of_hermitian_contraction ℂ).toRatAlgHom.comp (local_transform_compatibility U ρ i).val) x _).trans
          (by rw [p.2, map_zero])))) (fun x => skew_adjoint_of_hermitian_contraction ℂ x.1) (fun x p => ⟨x, p, rfl⟩) fun x y _ _ e => Subtype.ext (modulus_inj e))
  have mem := fun c (p : power_series_order_ideal g × power_series_order_ideal g) => And.intro ((MulEquivClass.apply_mem_center_iff (α c)).2 (π (single p.1 p.2 1)).2)
    ((aeval_algHom_apply (α c) _ _).trans ((congrArg _ (Subtype.ext ((aeval_algHom_apply (local_transform_compatibility U ρ i).val _ _).symm.trans
      (π (single p.1 p.2 1)).1.1.aeval_self_charpoly))).trans (map_zero _)))
  refine ⟨fun c => f fun p => α c (π (single p.1 p.2 1)), fun c₁ c₂ e => ?_⟩
  have e : (α c₁).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π = (α c₂).toLinearMap ∘ₗ (Subalgebra.val _).toLinearMap ∘ₗ π :=
    Matrix.ext_linearMap ℚ fun a b => LinearMap.ext_ring (congrFun (hf _ _ (mem c₁) (mem c₂) e) (a, b))
  obtain ⟨F, hF⟩ := LinearMap.exists_extend (p := (local_transform_compatibility U ρ i).toSubmodule)
    ((local_transform_compatibility U ρ i).val.toLinearMap ∘ₗ ((α c₁).symm.trans (α c₂)).toLinearMap)
  replace hF : ∀ x : local_transform_compatibility U ρ i, F x.1 = (α c₂ ((α c₁).symm x)).1 := LinearMap.congr_fun hF
  obtain ⟨_, n1, ⟨n, rfl⟩, power_growth_estimate_of_le_pow⟩ := d.exists_unit_intertwiner_2 F (fun a m => hF ⟨a, m⟩ ▸ Subtype.property _) (fun a p b q =>
    (hF (⟨a, p⟩ * ⟨b, q⟩)).trans (by rw [map_mul, map_mul, hF ⟨a, p⟩, hF ⟨b, q⟩]; rfl)) fun r p q => by
      have s := LinearMap.congr_fun k ⟨_, (MulEquivClass.apply_mem_center_iff (α c₁).symm).2 ((ce (x := ⟨r, p⟩)).2 q)⟩
      have := LinearMap.congr_fun e ((α c₁).symm ⟨r, p⟩).1
      simp only [LinearMap.comp_apply, show π ((α c₁).symm ⟨r, p⟩).1 = _ from s] at this
      exact (hF ⟨r, p⟩).trans (congrArg Subtype.val (this.symm.trans ((α c₁).apply_symm_apply _)))
  refine ⟨c₂.γ * n * c₁.γ⁻¹, fun x m => ?_, fun b m => (intertwine_conj_iff _ _ _ _ _).2 (centralizer_elements_commute n1 m)⟩
  rw [← hα c₁ x m, ← hα c₂ x m]
  exact (intertwine_conj_iff _ _ _ _ _).2 ((power_growth_estimate_of_le_pow _ (Subtype.property _)).symm.trans (by rw [hF, AlgEquiv.symm_apply_apply]))⟩

theorem ordered_family_iso_mul (l1 : SiegelGeometry.coefficientNorm_1) (tendsto_inv_pow_at_top_zero : matrix_commutator_eq_twice_ad_action) (r1 : prime_matrix_condition_26) (finite_evaluation_model : period_lattice_shift_condition) : square_corner_polynomial_hypothesis := fun D g => by
  classical
  obtain ⟨a, h1⟩ := exists_unit_intertwiner finite_evaluation_model D g
  refine ⟨a * ((2 + 1) ^ Fintype.card (power_series_order_ideal g) ^ 2 + 1), fun y U ρ τ i h => ?_⟩
  have z := (r1 D g).choose_spec y U ρ τ i h
  obtain ⟨f, hf⟩ := h1 y U ρ τ i h z
  obtain ⟨f', hf'⟩ := rep (C := Fin ((2 + 1) ^ Fintype.card (power_series_order_ideal g) ^ 2 + 1)) (R := fun c₁ c₂ : RationalAndLocalMatrixData y U ρ i => ∀ φ, intertwiner_subalgebra c₁ c₂ φ →
      skew_adjoint_of_hermitian_contraction ℝ φ * complex_of_rooted_direction_system c₁.τ = complex_of_rooted_direction_system c₂.τ * skew_adjoint_of_hermitian_contraction ℝ φ) exists_unit_intertwiner_1 fun o => by
    let T := fun j : upper_half_plane_relation g ℝ => j * j = -1 ∧ intertwiner_subalgebra o o (j - complex_of_rooted_direction_system o.τ) ∧
      ∀ b ∈ matrix_radius_condition U ρ i, skew_adjoint_of_hermitian_contraction ℝ (o.γ.1 * b * o.γ⁻¹.1) * j = j * skew_adjoint_of_hermitian_contraction ℝ (o.γ.1 * b * o.γ⁻¹.1)
    have cm : ∀ j j', T j → T j' → j * j' = j' * j := fun j j' p q => by
      simpa [sub_mul, mul_sub] using intertwiner_subalgebra.conjugate_commutation_criterion z (PeriodIsogenyData.mem_period_index_set h) ((differential_subsystem_condition o o ℝ).sub_mem p.2.1 q.2.1 :) q.2.2
    obtain ⟨f, hf⟩ := exists_injective_labeling_on_growth_set (growth_bounds_of_inj_on (T := T) (integral_family_over_fraction_field (S := complexify_matrix_1 '' {j | T j}) (p := X ^ 2 + 1) (d := 2) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩
      exact SemiconjBy.map (cm x y p q) complexify_matrix_1) (by
      rintro _ ⟨x, p, rfl⟩ _ ⟨y, q, rfl⟩ n
      rw [← map_sub, IsNilpotent.map_iff complexify_matrix_injective] at n
      refine congrArg _ (sub_eq_zero.1 (((n.pow_succ 1).smul (4 : ℝ)⁻¹).isUnit_add_one.mul_right_eq_zero.1 ?_))
      rw [add_mul, smul_mul_assoc, show (x - y) ^ (1 + 1) * (x - y) = -(4 : ℝ) • (x - y) by
        simp only [pow_succ, pow_zero, one_mul, sub_mul, mul_sub, p.1, q.1, cm y x q p, mul_assoc x y]
        simp only [← mul_assoc x x, p.1, neg_mul, mul_neg, one_mul, mul_one]
        module, one_mul]
      module) (X_pow_add_C_ne_zero two_pos 1) (natDegree_X_pow_add_C (r := 1)).le (by
      rintro _ ⟨x, p, rfl⟩
      simp only [map_add, map_pow, aeval_X, map_one]
      rw [pow_two, ← map_mul, p.1, map_neg, map_one, neg_add_cancel])) complexify_matrix_1 (fun x p => ⟨x, p, rfl⟩) fun _ _ _ _ e => complexify_matrix_injective e)
    choose! u hu using fun c (p : ∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra o c φ.1) => show ∃ u : (upper_half_plane_relation g ℝ)ˣ, intertwiner_subalgebra o c u.1 from
      p.elim fun φ p => ⟨Units.map (skew_adjoint_of_hermitian_contraction (ι := power_series_order_ideal g) ℝ).toMonoidHom φ, p.skew_adjoint_of_hermitian_contraction ℝ⟩
    have t : ∀ c, (∃ φ : (upper_half_plane_relation g ℚ)ˣ, intertwiner_subalgebra o c φ.1) → T ((u c)⁻¹.1 * complex_of_rooted_direction_system c.τ * (u c).1) := fun c p => by
      have k := fun b m => (SemiconjBy.mul_left (SemiconjBy.mul_left ((hu c p).exi_104.2 b m) (c.en b m).1.symm)
        ((hu c p).2 b m)).eq
      refine ⟨?_, ⟨span_cast_le.2 fun x m => ?_, fun b m => SemiconjBy.sub_left (k b m) (o.en b m).1.symm⟩, fun b m => (k b m).symm⟩
      · simp only [mul_assoc, Units.mul_inv_cancel_left]
        rw [← mul_assoc (complex_of_rooted_direction_system _), ((l1 g).1 _ c.re.2.1).1, neg_mul, one_mul, mul_neg, Units.inv_mul]
      have k := span_cast_le.1 (hu c p).1
      rw [sub_mul, mul_sub, sub_eq_sub_iff_sub_eq_sub, (tendsto_inv_pow_at_top_zero _ _ _ _ _ _ o.re x m).2, ← (u c).mul_right_inj, mul_sub,
        mul_smul_comm, k _ (L.ad_mem_of_mem_derivation_residue c.re.1.1.2.2 x m), ← smul_mul_assoc, ← (tendsto_inv_pow_at_top_zero _ _ _ _ _ _ c.re x m).2, ← mul_assoc (u c).1 (matrix_lattice_of_coprime_level _ _ x),
        k x m]
      simp only [mul_assoc, Units.mul_inv_cancel_left, k x m, sub_mul]
    refine ⟨fun c => f ((u c)⁻¹.1 * complex_of_rooted_direction_system c.τ * (u c).1), fun c₁ c₂ p q e φ s => ?_⟩
    have := intertwiner_subalgebra.conjugate_commutation_criterion z (PeriodIsogenyData.mem_period_index_set h) (((hu _ q).exi_104.mul (s.skew_adjoint_of_hermitian_contraction ℝ)).mul (hu _ p)) (t _ p).2.2
    nth_rw 2 [hf _ _ (t _ p) (t _ q) e] at this
    exact (intertwine_conj_iff (u c₁)⁻¹ (u c₂)⁻¹ _ _ _).1 this
  exact ⟨fun c => finProdFinEquiv (f c, f' c), fun c₁ c₂ e => have := Prod.ext_iff.1 (finProdFinEquiv.injective e)
    ⟨hf _ _ this.1, hf' _ _ this.2 (hf _ _ this.1)⟩⟩

end finite_scale_index.ClosedProjectiveEmbedding
