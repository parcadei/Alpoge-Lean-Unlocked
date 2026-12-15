import P.Value_M29088

noncomputable section
namespace w_arith.UniformTestBounds
open has_bounded_polynomial_representation.V Module IsLocalRing ValuedLinearIndependence_1
open scoped Classical

theorem exists_compatible_lift (h : ExactBlockTests) : Lift := by
  intro K L _ _ _ _ _ _ W hW f m Q ν c S hS analytic_condition_12 hd y hy
  obtain ⟨ist_101, ite_101, hV, -, -⟩ := h.basic K L W hW
  have ite_102 : ∀ V : ValuationExtensionWithFrame L W, Mie_100 (ResidueField W) V.extended_coordinate_values := fun V => (hV V).1
  have hfin := (h.closure K L W hW f ν.tr).1
  have := hfin.fintype
  obtain ⟨hg, huniq, exists_weighted_homogeneous_monic_relation, -⟩ := h.exact K L W hW f m Q ν
  obtain ⟨e, -, hlo_136, hind, hmem⟩ := h.lattice K L W hW f ν.tr (galois_double_theta_translate c.D) inferInstance
  have he : ∀ i, e i ∈ galois_double_theta_translate c.D ∧ ∀ V ∈ exists_bounded_irreducible_cover W f, e i ∈ V.V := fun i =>
    (hmem _).1 ⟨Pi.single i 1, fun j => by
      rw [Pi.single_apply]; split_ifs
      exacts [one_mem _, zero_mem _], by simp [Pi.single_apply]⟩
  have hgl : ∀ i, c.extension_values_compatible fun V => V.dist_le_of_rare_residue_error (e i) := fun i =>
    (((h.sections K L W hW f ν.tr).1 c).2 _ (he i).1 (he i).2).2
  have ht : ∀ b : PolynomialIdentityWitness L W, b.1 ∈ exists_bounded_irreducible_cover W f → b.1.dist_le_of_rare_residue_error (c.t (b.exists_column_choice_for_det_product f)) ≠ 0 := fun b hb =>
    b.1.residue_ne_zero_iff_valuation_eq_one.2 (c.unit b hb)
  have pick : ∀ O : ν.N.image fun b => b.exists_column_choice_for_det_product f, ∃ τ ∈ ν.N, ∃ σ ∈ ν.N, τ.exists_column_choice_for_det_product f = O ∧ σ.exists_column_choice_for_det_product f = O ∧ τ ≠ σ ∧
      τ.1 ∉ S := by
    rintro ⟨O, hO⟩
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hO
    obtain ⟨b', hb', ne, eq⟩ := ν.pair b hb
    by_cases s : b.1 ∈ S
    · exact ⟨b', hb', b, hb, eq, rfl, ne, fun s' => ne (analytic_condition_12 _ hb' _ hb s' s eq)⟩
    · exact ⟨b, hb, b', hb', rfl, eq, ne.symm, s⟩
  choose τ h_loc_14903 σ h_loc_14333 h_arg_13059 h_arg_7913 ne τS using pick
  let val : ∀ b ∈ ν.N, (∀ V : exists_bounded_irreducible_cover W f, galois_double_theta_translate (c.E V.1)) →ₗ[ResidueField W] ResidueField W := fun b hb =>
    value_1 (c.E b.1) b.2 _ (ht b (ν.on b hb)) (c.closed b (ν.on b hb)) ∘ₗ
      LinearMap.proj (φ := fun V : exists_bounded_irreducible_cover W f => galois_double_theta_translate (c.E V.1)) ⟨b.1, ν.on b hb⟩
  let δ := LinearMap.pi fun O => val _ (h_loc_14903 O) - val _ (h_loc_14333 O)
  have ker : ∀ z (hz : c.extension_values_compatible z), δ (fun V => ⟨z V.1, hz.1 V.1 V.2⟩) = 0 := fun z hz => funext fun O =>
    sub_eq_zero.2 (hz.2 _ _ (ν.on _ (h_loc_14903 O)) (ν.on _ (h_loc_14333 O)) ((h_arg_13059 O).trans (h_arg_7913 O).symm))
  have surj : Function.Surjective δ := fun a => by
    let w : PolynomialIdentityWitness L W → ResidueField W := Function.extend τ a 0
    have inj : Function.Injective τ := fun O O' e => Subtype.ext (by rw [← h_arg_13059, e, h_arg_13059])
    have tez_100 : ∀ O, w (τ O) = a O := inj.extend_apply a 0
    have wei_121 : ∀ b, (¬ ∃ O, τ O = b) → w b = 0 := fun b hb => Function.extend_apply' _ _ _ hb
    have : ∀ V : exists_bounded_irreducible_cover W f, ∃ z ∈ galois_double_theta_translate (c.E V.1), ∀ P ∈ exists_nearby_value_with_bounded_finset ν.N V.1,
        P.ev (z / V.1.dist_le_of_rare_residue_error (c.t (PolynomialIdentityWitness.exists_column_choice_for_det_product ⟨V.1, P⟩ f))) = w ⟨V.1, P⟩ := fun V => by
      by_cases s : V.1 ∈ S
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [wei_121 _ fun ⟨O, e⟩ => τS O (by rw [e]; exact s)]
        exact P.eval_eq_quadratic_remainder (by simp)
      · exact analytic_interpolation_of_height_bound h.exists_nonsingular_derivative_matrix _ _ _ (fun P => ht ⟨V.1, P⟩ V.2) (fun P => c.closed ⟨V.1, P⟩ V.2)
          (le_trans (add_le_add_right (root_fiber_cardinality ν V.1) _) (hd V.1 V.2 s)) fun P => w ⟨V.1, P⟩
    choose z hz hw using this
    refine ⟨fun V => ⟨z V, hz V⟩, funext fun O => ?_⟩
    have e1 := hw ⟨_, ν.on _ (h_loc_14903 O)⟩ (τ O).2 (mem_glued_image_iff.2 (h_loc_14903 O))
    have e2 := hw ⟨_, ν.on _ (h_loc_14333 O)⟩ (σ O).2 (mem_glued_image_iff.2 (h_loc_14333 O))
    have spe_100 := wei_121 (σ O) fun ⟨O', e⟩ => ne O (by
      rw [← e, show O' = O from Subtype.ext (by rw [← h_arg_13059, e, h_arg_7913])])
    exact (congrArg₂ (· - ·) (e1.trans (tez_100 O)) (e2.trans spe_100)).trans (sub_zero _)
  have card : ν.N.card ≤ 2 * Fintype.card (ν.N.image fun b => b.exists_column_choice_for_det_product f) := by
    refine le_trans (Finset.card_le_card (t := Finset.univ.image τ ∪ Finset.univ.image σ) fun b hb => ?_)
      ((Finset.card_union_le _ _).trans (by
        rw [two_mul]; exact add_le_add Finset.card_image_le Finset.card_image_le))
    let O : ν.N.image fun b => b.exists_column_choice_for_det_product f := ⟨b.exists_column_choice_for_det_product f, Finset.mem_image_of_mem _ hb⟩
    rcases (huniq _ _ (ν.on _ (h_loc_14903 O)) (ν.on _ (h_loc_14333 O)) ((h_arg_13059 O).trans (h_arg_7913 O).symm) (ne O)).2 b (ν.on b hb) (h_arg_13059 O)
      with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.2 ⟨O, Finset.mem_univ _, e.symm⟩)
  have dim : finrank (ResidueField W) (∀ V : exists_bounded_irreducible_cover W f, galois_double_theta_translate (c.E V.1)) ≤
      finrank K (galois_double_theta_translate c.D) + Fintype.card (ν.N.image fun b => b.exists_column_choice_for_det_product f) := by
    have e1 := local_section_differential c.D
    have e2 := exists_weighted_homogeneous_monic_relation c
    rw [← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype] at e2 hg
    have spe_100 : ∑ V : exists_bounded_irreducible_cover W f, (2 * (lie_residual_commutes (c.E V.1) : ℤ) + (2 * V.1.g - 2)) =
        ∑ V : exists_bounded_irreducible_cover W f, 2 * (c.E V.1).degree := Finset.sum_congr rfl fun V _ => by
      have := (h.exists_nonsingular_derivative_matrix _ V.1.extended_coordinate_values).1 (c.E V.1) (by
        by_cases s : V.1 ∈ S
        · have := (hS _ s).1
          rw [(hS _ s).2, map_zero]
          unfold ValuationExtensionWithFrame.g at this
          omega
        · have := hd _ V.2 s
          unfold ValuationExtensionWithFrame.g TranscendentalPlaceData.filtration_data_of_injective_cast at this
          omega)
      unfold ValuationExtensionWithFrame.g
      omega
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Nat.cast_sum] at spe_100
    rw [finrank_pi_fintype]
    unfold lie_residual_commutes at e1 spe_100
    omega
  have := linear_independence_in_kernel δ surj (fun i V => ⟨V.1.dist_le_of_rare_residue_error (e i), (hgl i).1 V.1 V.2⟩)
    (LinearIndependent.of_comp (LinearMap.pi fun V : exists_bounded_irreducible_cover W f => (galois_double_theta_translate (c.E V.1)).subtype ∘ₗ
      LinearMap.proj (φ := fun V : exists_bounded_irreducible_cover W f => galois_double_theta_translate (c.E V.1)) V) hind) (fun i => ker _ (hgl i)) dim (ker y hy)
  obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 this
  choose a' ha' using fun i => residue_surjective (a i)
  refine ⟨∑ i, (a' i : K) • e i, Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (he i).1, fun V hV => ?_⟩
  obtain ⟨e1, e2⟩ := residue_sum_smul_2 V e (fun i => (he i).2 V hV) a'
  refine ⟨e1, e2.trans ?_⟩
  simpa [ha'] using congrArg Subtype.val (congrFun ha ⟨V, hV⟩)

end w_arith.UniformTestBounds
