import P.ModelLiftingPrinciples_M65371

noncomputable section

namespace w_arith.SmoothCurve_1

open PolynomialLinearAlgebra_1

namespace finite_span_condition_holds

open Module IntermediateField IsLocalRing

variable {M : ProjectiveImageCriterion}

def affine_ratio_relations (ψ : M.K) (A : Subalgebra M.O M.K) : AddSubgroup M.K where
  carrier := {x | flag_vanishing_condition ψ A x}
  add_mem' {x y} hx hy := by
    have hx' : flag_vanishing_condition ψ A x := hx
    have hy' : flag_vanishing_condition ψ A y := hy
    intro P hP hA hψ
    rw [mul_add]
    exact add_mem (hx' P hP hA hψ) (hy' P hP hA hψ)
  zero_mem' := by
    intro P _ _ _
    rw [mul_zero]
    exact P.zero_mem
  neg_mem' {x} hx := by
    have hx' : flag_vanishing_condition ψ A x := hx
    intro P hP hA hψ
    rw [mul_neg]
    exact neg_mem (hx' P hP hA hψ)

lemma flag_vanishing_mul_or {ψ : M.K} {A : Subalgebra M.O M.K} {a x : M.K} (ha : a ∈ A)
    (hx : flag_vanishing_condition ψ A x) : flag_vanishing_condition ψ A (a * x) := by
  intro P hP hA hψ
  rw [mul_left_comm]
  exact mul_mem (hA ha) (hx P hP hA hψ)

lemma exists_factor_of_flag_vanishing {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L} {A : Subalgebra M.O M.K}
    {ψ t x : M.K} (hA : CompatibleValuedDerivations Γ Q A) (ht : IntegralMonicRelation ψ A t) (hx : x ∈ A)
    (wed_100 : flag_vanishing_condition ψ A x) : ∃ a' ∈ A, x = t * a' := by
  refine (ht.2 x hx).1 ?_
  refine hA.normal (x * ψ) ?_
  intro P hP h_loc_6647
  by_cases hψ : ψ ∈ P
  · exact mul_mem (h_loc_6647 hx) hψ
  · rw [mul_comm]
    exact wed_100 P hP h_loc_6647 hψ

lemma transcendental_inv {F K : Type} [Field F] [Field K] [Algebra F K] {ψ : K}
    (hψ : Transcendental F ψ) : Transcendental F ψ⁻¹ :=
  fun h => hψ (IsAlgebraic.inv_iff.mp h)

lemma flag_vanishing_inv_mul (h_arg_685 : dedekind_local_condition_1) {ψ : M.K} (hψ : Transcendental M.F ψ)
    (A : Subalgebra M.O M.K) {r : M.K} (hr : r ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹) :
    flag_vanishing_condition ψ A (ψ⁻¹ * r) := by
  intro P hP _ h_loc_13337
  have hinv : ψ⁻¹ ∈ P := (P.mem_or_inv_mem ψ).resolve_left h_loc_13337
  have hsub := ((h_arg_685 M.F M.K M.function.1 ψ⁻¹ (transcendental_inv hψ)).2.1 P hP).2 hinv
  rw [← mul_assoc, mul_inv_cancel₀ hψ.ne_zero, one_mul]
  exact hsub hr

lemma adjoin_inv_eq_adjoin_1 {F K : Type} [Field F] [Field K] [Algebra F K] (ψ : K) : F⟮ψ⁻¹⟯ = F⟮ψ⟯ := by
  apply le_antisymm
  · rw [adjoin_simple_le_iff]
    exact inv_mem (mem_adjoin_simple_self F ψ)
  · rw [adjoin_simple_le_iff]
    simpa using inv_mem (mem_adjoin_simple_self F ψ⁻¹)

lemma eval_weighted_homogeneous_scale {O F ι : Type} [CommRing O] [IsDomain O] [ValuationRing O] [Field F] [Algebra O F]
    [IsFractionRing O F] [Fintype ι] (g : ι → F) (hg : ∃ i, g i ≠ 0) :
    ∃ c : F, c ≠ 0 ∧ ∃ d : ι → O, (∀ i, algebraMap O F (d i) = c * g i) ∧ ∃ i, IsUnit (d i) := by
  classical
  obtain ⟨i₀, -, hi₀⟩ := Finset.exists_max_image Finset.univ
    (fun i => ValuationRing.valuation O F (g i)) ⟨hg.choose, Finset.mem_univ _⟩
  have eva_108 : g i₀ ≠ 0 := by
    intro h
    obtain ⟨i, hi⟩ := hg
    have h1 := hi₀ i (Finset.mem_univ _)
    rw [h, map_zero] at h1
    exact hi ((Valuation.zero_iff _).mp (le_antisymm h1 zero_le))
  have hint : ∀ i, ∃ d : O, algebraMap O F d = (g i₀)⁻¹ * g i := by
    intro i
    rw [← ValuationRing.mem_integer_iff, Valuation.mem_integer_iff, map_mul, map_inv₀]
    rw [inv_mul_le_one₀]
    · exact hi₀ i (Finset.mem_univ _)
    · exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr eva_108)
  choose d hd using hint
  refine ⟨(g i₀)⁻¹, inv_ne_zero eva_108, d, hd, i₀, ?_⟩
  have h1 : algebraMap O F (d i₀) = algebraMap O F 1 := by
    rw [hd, inv_mul_cancel₀ eva_108, map_one]
  rw [IsFractionRing.injective O F h1]
  exact isUnit_one

lemma exists_finite_iterate_representatives (hPl : MarkedSubalgebraFamily) (h_loc_8050 : DifferentialCoordinateSystem) {Γ : DifferentialMatrixModel M} {Q : ValuationSubring Γ.L}
    {A : Subalgebra M.O M.K} {ψ : M.K} (hA : CompatibleValuedDerivations Γ Q A) (t : Γ.V) (ht : IntegralMonicRelation ψ A t.1)
    (π : M.O) (hπ : π ∈ maximalIdeal M.O) :
    ∃ α : Fin (finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ t)) → Γ.V, (∀ j, (α j).1 ∈ A) ∧
      ∀ (d : Fin (finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ t)) → M.O) (y : M.K), y ∈ A →
        flag_vanishing_condition ψ A (∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y) →
          ∀ j, d j ∈ maximalIdeal M.O := by
  classical
  obtain ⟨-, -, -, hW⟩ := hPl M.extended_coordinate_values Γ.L (h_loc_8050 M Γ).2.1
  have hball : ∀ σ f, f ∈ exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q σ ↔ Q.valuation f ≤ Q.valuation σ :=
    fun σ => ((hW Q hA.base).2 σ).1
  obtain ⟨v, wed_100⟩ : ∃ v : Fin (finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ t)) → Quot (exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1) (exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q (Γ.ρ t)),
      LinearIndependent M.extended_coordinate_values v := by
    by_cases hfin : FiniteDimensional M.extended_coordinate_values (Quot (exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1) (exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q (Γ.ρ t)))
    · exact ⟨_, (Module.finBasis M.extended_coordinate_values _).linearIndependent⟩
    · have h0 : finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ t) = 0 := Module.finrank_of_not_finite hfin
      have : IsEmpty (Fin (finrank_quotient_eq_index M.extended_coordinate_values Q (Γ.ρ t))) := by
        rw [h0]
        infer_instance
      exact ⟨fun j => (IsEmpty.false j).elim, linearIndependent_empty_type⟩
  have hlift : ∀ j, ∃ a : Γ.V, a.1 ∈ A ∧ ∃ h : Γ.ρ a ∈ exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1,
      Submodule.Quotient.mk ⟨Γ.ρ a, h⟩ = v j := by
    intro j
    obtain ⟨⟨f, hf⟩, hfv⟩ := Submodule.Quotient.mk_surjective _ (v j)
    have h_mem_1557 : f ∈ (Q : Set Γ.L) := by
      have h1 := (hball 1 f).1 hf
      rw [map_one] at h1
      exact (Q.valuation_le_one_iff f).1 h1
    rw [← hA.image] at h_mem_1557
    obtain ⟨a, h_le_6884, rfl⟩ := h_mem_1557
    exact ⟨a, h_le_6884, hf, hfv⟩
  choose α h_le_835 h_loc_5756 h_loc_3241 using hlift
  refine ⟨α, h_le_835, fun d y hy h_mem_816 => ?_⟩
  have hxA : ∑ j, algebraMap M.O M.K (d j) * (α j).1 + algebraMap M.O M.K π * y ∈ A :=
    A.add_mem (A.sum_mem fun j _ => A.mul_mem (A.algebraMap_mem _) (h_le_835 j))
      (A.mul_mem (A.algebraMap_mem _) hy)
  obtain ⟨a', h_arg_13428, hxa⟩ := exists_factor_of_flag_vanishing hA ht hxA h_mem_816
  have hx1 : (∑ j, ⟨_, Γ.base (d j)⟩ * α j + ⟨_, Γ.base π⟩ * ⟨y, hA.le hy⟩ : Γ.V) =
      t * ⟨a', hA.le h_arg_13428⟩ := by
    apply Γ.V.subtype_injective
    simp only [map_add, map_sum, map_mul, ValuationSubring.subtype_apply]
    exact hxa
  have hx2 := congrArg Γ.ρ hx1
  simp only [map_add, map_sum, map_mul, Γ.const, (residue_eq_zero_iff π).mpr hπ, map_zero,
    zero_mul, add_zero] at hx2
  have h_mem_1692 : Γ.ρ ⟨a', hA.le h_arg_13428⟩ ∈ Q := by
    have : Γ.ρ ⟨a', hA.le h_arg_13428⟩ ∈ (Q : Set Γ.L) := by
      rw [← hA.image]
      exact ⟨_, h_arg_13428, rfl⟩
    exact this
  have hmem : ∑ j, residue M.O (d j) • Γ.ρ (α j) ∈ exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q (Γ.ρ t) := by
    rw [hball]
    simp only [Algebra.smul_def]
    rw [hx2, map_mul]
    exact mul_le_of_le_one_right' ((Q.valuation_le_one_iff _).2 h_mem_1692)
  have house_zero_2 : ∑ j, residue M.O (d j) • v j = 0 := by
    have h1 : ∑ j, residue M.O (d j) • v j = (((exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q (Γ.ρ t)).submoduleOf
        (exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1)).mkQ (∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_loc_5756 j⟩ : exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1))) := by
      simp only [map_sum, map_smul, Submodule.mkQ_apply, h_loc_3241]
    rw [h1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    show ((∑ j, residue M.O (d j) • (⟨Γ.ρ (α j), h_loc_5756 j⟩ : exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1) : exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q 1) : Γ.L)
      ∈ exists_ball_differentiable_scaled_chart M.extended_coordinate_values Q (Γ.ρ t)
    rw [Submodule.coe_sum]
    exact hmem
  intro j
  exact (residue_eq_zero_iff _).mp (Fintype.linearIndependent_iff.mp wed_100 _ house_zero_2 j)

end finite_span_condition_holds

theorem finite_span_condition_holds : subspace_degree_of_pairing_cone := by
  intro h_loc_3615 h_arg_685 hPl h_loc_8050 _ h_arg_9487 M ι _ Γ Q A ψ hA hinj hψ t ht
  classical
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible M.O
  have h_mem_1101 : π ∈ IsLocalRing.maximalIdeal M.O := (IsLocalRing.mem_maximalIdeal _).mpr hπ.not_isUnit
  have uniformizer_ne_zero_1 : π ≠ 0 := hπ.ne_zero
  have h_loc_12275 : algebraMap M.O M.K π ≠ 0 := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (map_ne_zero _).mpr ((map_ne_zero_iff _ (IsFractionRing.injective M.O M.F)).mpr uniformizer_ne_zero_1)
  have hl := fun i => finite_span_condition_holds.exists_finite_iterate_representatives hPl h_loc_8050 (hA i) (t i) (ht i) π h_mem_1101
  choose α h_le_835 h_loc_18816 using hl
  have happ : ∀ p : (Σ i, Fin (finrank_quotient_eq_index M.extended_coordinate_values (Q i) ((Γ i).ρ (t i)))), ∃ b ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹,
      ∀ k, ∃ a' ∈ A k, flag_vanishing_condition ψ (A k) (b - (if k = p.1 then
        (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - a') := by
    intro p
    refine h_arg_9487 M ι Γ Q A ψ hA hinj hψ _ (fun k => ⟨π, uniformizer_ne_zero_1, ?_⟩)
    split_ifs with h
    · subst h
      rw [Algebra.smul_def, ← mul_assoc, mul_inv_cancel₀ h_loc_12275, one_mul]
      exact h_le_835 _ _
    · rw [smul_zero]
      exact (A k).zero_mem
  choose b h_mem_1178 w h_lt_62 hw using happ
  have h_mem_2443 : algebraMap M.O M.K π ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ := by
    rw [IsScalarTower.algebraMap_apply M.O M.F M.K]
    exact (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).algebraMap_mem _
  have h_loc_3608 : ∀ p, algebraMap M.O M.K π * b p ∈ (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule :=
    fun p => (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).mul_mem h_mem_2443 (h_mem_1178 p)
  have h_inj_64 := finite_span_condition_holds.transcendental_inv hψ
  have h_loc_15005 := h_arg_685 M.F M.K M.function.1 ψ⁻¹ h_inj_64
  have hrank := h_loc_15005.2.2.2.2
  rw [finite_span_condition_holds.adjoin_inv_eq_adjoin_1] at hrank
  have hind : LinearIndependent M.F (fun p => (Submodule.Quotient.mk
      (⟨algebraMap M.O M.K π * b p, h_loc_3608 p⟩ : (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule) :
      Quot (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule
        ((exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹)))) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    by_contra eva_108
    push Not at eva_108
    obtain ⟨c, -, d, hd, ⟨k₀, j₀⟩, hu⟩ := finite_span_condition_holds.eval_weighted_homogeneous_scale (O := M.O) g eva_108
    have hg' : ((∑ p, g p • (⟨algebraMap M.O M.K π * b p, h_loc_3608 p⟩ :
        (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule) : (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule) : M.K) ∈
        (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹) := by
      have h1 : Submodule.mkQ (((exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule.map
          (LinearMap.mulLeft M.F ψ⁻¹)).submoduleOf
          (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule) (∑ p, g p • (⟨algebraMap M.O M.K π * b p, h_loc_3608 p⟩ :
          (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule)) = 0 := by
        rw [map_sum]
        simpa only [map_smul, Submodule.mkQ_apply] using hg
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      exact h1
    rw [Submodule.coe_sum] at hg'
    obtain ⟨r, hr, hr'⟩ := Submodule.mem_map.mp hg'
    rw [LinearMap.mulLeft_apply] at hr'
    have hy : ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) =
        ψ⁻¹ * (algebraMap M.F M.K c * r) := by
      rw [mul_left_comm, hr', Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [IsScalarTower.algebraMap_apply M.O M.F M.K, hd p, Submodule.coe_smul, Algebra.smul_def,
        map_mul, mul_assoc]
    have h_loc_16502 : algebraMap M.F M.K c * r ∈ exists_seq_lift_with_algebraic_extension M.F ψ⁻¹ :=
      (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).mul_mem ((exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).algebraMap_mem c) hr
    have hvy := finite_span_condition_holds.flag_vanishing_inv_mul h_arg_685 hψ (A k₀) h_loc_16502
    rw [← hy] at hvy
    have hlo_101 : flag_vanishing_condition ψ (A k₀) (∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
        - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀)) := by
      refine (finite_span_condition_holds.affine_ratio_relations ψ (A k₀)).sum_mem fun p _ => ?_
      refine finite_span_condition_holds.flag_vanishing_mul_or ((A k₀).algebraMap_mem _) ?_
      have h1 := finite_span_condition_holds.flag_vanishing_mul_or ((A k₀).algebraMap_mem π) (hw p k₀)
      have he : algebraMap M.O M.K π * b p - (if k₀ = p.1 then (α p.1 p.2).1 else 0) -
          algebraMap M.O M.K π * w p k₀ = algebraMap M.O M.K π * (b p - (if k₀ = p.1 then
          (algebraMap M.O M.K π)⁻¹ * (α p.1 p.2).1 else 0) - w p k₀) := by
        split_ifs
        · rw [mul_sub, mul_sub, ← mul_assoc, mul_inv_cancel₀ h_loc_12275, one_mul]
        · ring
      rw [he]
      exact h1
    have hsplit : ∑ p : (Σ i, Fin (finrank_quotient_eq_index M.extended_coordinate_values (Q i) ((Γ i).ρ (t i)))),
        algebraMap M.O M.K (d p) * (if k₀ = p.1 then (α p.1 p.2).1 else 0) =
        ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single k₀]
      · simp
      · intro i _ hi
        simp [Ne.symm hi]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hx : flag_vanishing_condition ψ (A k₀) (∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
        algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀) := by
      have h1 : flag_vanishing_condition ψ (A k₀) (_ - _) := (finite_span_condition_holds.affine_ratio_relations ψ (A k₀)).sub_mem hvy hlo_101
      have he : ∑ j, algebraMap M.O M.K (d ⟨k₀, j⟩) * (α k₀ j).1 +
          algebraMap M.O M.K π * ∑ p, algebraMap M.O M.K (d p) * w p k₀ =
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p) -
          ∑ p, algebraMap M.O M.K (d p) * (algebraMap M.O M.K π * b p
            - (if k₀ = p.1 then (α p.1 p.2).1 else 0) - algebraMap M.O M.K π * w p k₀) := by
        rw [← hsplit, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun p _ => ?_
        ring
      rw [he]
      exact h1
    have hyA : ∑ p, algebraMap M.O M.K (d p) * w p k₀ ∈ A k₀ :=
      (A k₀).sum_mem fun p _ => (A k₀).mul_mem ((A k₀).algebraMap_mem _) (h_lt_62 p k₀)
    have hmax := h_loc_18816 k₀ (fun j => d ⟨k₀, j⟩) _ hyA hx j₀
    exact ((IsLocalRing.mem_maximalIdeal _).mp hmax) hu
  have hfd : FiniteDimensional (IntermediateField.adjoin M.F {ψ}) M.K :=
    (h_loc_3615 M.F M.K M.function.1).1 ψ hψ
  have hpos : 0 < Module.finrank (IntermediateField.adjoin M.F {ψ}) M.K := Module.finrank_pos
  have : Module.Finite M.F (Quot (exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule
      ((exists_seq_lift_with_algebraic_extension M.F ψ⁻¹).toSubmodule.map (LinearMap.mulLeft M.F ψ⁻¹))) :=
    Module.finite_of_finrank_pos (hrank ▸ hpos)
  have hcard := hind.fintype_card_le_finrank
  rw [Fintype.card_sigma, hrank] at hcard
  simpa only [Fintype.card_fin] using hcard

end w_arith.SmoothCurve_1
