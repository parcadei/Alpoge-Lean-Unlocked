import P.ExistsColumnChoiceForDetProduct_M90629
import P.ModelLiftingPrinciples_M43019

noncomputable section

namespace w_arith.ValuedFieldExtensions_1

open w_arith.V.SchemeSetting_1

namespace integral_extension_condition_holds_1

variable {L K : Type} [Field L] [Field K] [Algebra L K]

theorem independent_derivation_frame {X : ProjectiveImageCriterion L K} {b : Fin (X.M + 1)} {n : ℕ} {z : Fin n → K}
    (hgen : ∀ w ∈ X.exists_chart_for_parameter_fiber b, KaehlerDifferential.D L K w ∈
      Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))) :
    Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i)) = ⊤ := by
  set N := Submodule.span K (Set.range fun i => KaehlerDifferential.D L K (z i))
  rw [eq_top_iff, ← KaehlerDifferential.span_range_derivation L K, Submodule.span_le]
  rintro _ ⟨w, rfl⟩
  obtain ⟨a, s, ha, hs, -, rfl⟩ := exists_factor_of_residue_zero X b w
  rw [div_eq_mul_inv, Derivation.leibniz, Derivation.leibniz_inv]
  exact N.add_mem (N.smul_mem _ (N.smul_mem _ (hgen s hs))) (N.smul_mem _ (hgen a ha))

end integral_extension_condition_holds_1

theorem integral_extension_condition_holds_1 : point_coordinates_of_common_modulus_lift := by
  intro hdiff hgen L K _ _ _ _ X n b q z trace_bound_of_entry_bounds hmax hlo_136
  obtain ⟨τ, hτ⟩ := trace_bound_of_entry_bounds
  obtain ⟨h_arg_2829, h_loc_13017⟩ := (hdiff L K n).1 τ hτ.1
  have hli : LinearIndependent K (fun i => KaehlerDifferential.D L K (τ i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc a
    have h := congrArg (h_arg_2829 a).liftKaehlerDifferential hc
    simpa [map_sum, Derivation.liftKaehlerDifferential_comp_D, h_loc_13017] using h
  obtain ⟨h_loc_7315⟩ : Nonempty (Module.Basis (Fin n) K Ω[K⁄L]) :=
    ⟨Module.Basis.mk hli ((hdiff L K n).2.1 τ hτ).1.ge⟩
  have hc : ∀ w ∈ X.exists_chart_for_parameter_fiber b, ∃ c : Fin n → K, (∀ i, c i ∈ X.localRing_1 b q) ∧
      KaehlerDifferential.D L K w = ∑ i, c i • KaehlerDifferential.D L K (z i) :=
    fun w hw => hgen L K X n b q z hmax hlo_136 w (mem_local_ring_of_mem_ring q hw)
  have htop := integral_extension_condition_holds_1.independent_derivation_frame (b := b) (z := z) fun w hw => by
    obtain ⟨c, -, h⟩ := hc w hw
    rw [h]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_linIndep_36 : LinearIndependent K (fun i => KaehlerDifferential.D L K (z i)) :=
    linearIndependent_of_top_le_span_of_card_eq_finrank htop.ge
      (Module.finrank_eq_card_basis h_loc_7315).symm
  obtain ⟨exists_common_pullback_ring, hbz⟩ : ∃ exists_common_pullback_ring : Module.Basis (Fin n) K Ω[K⁄L],
      ∀ i, exists_common_pullback_ring i = KaehlerDifferential.D L K (z i) :=
    ⟨Module.Basis.mk h_linIndep_36 htop.ge, fun i => Module.Basis.mk_apply h_linIndep_36 htop.ge i⟩
  obtain ⟨D, hD⟩ : ∃ D : Fin n → Derivation L K K,
      ∀ a w, D a w = exists_common_pullback_ring.coord a (KaehlerDifferential.D L K w) :=
    ⟨fun a => (exists_common_pullback_ring.coord a).compDer (KaehlerDifferential.D L K), fun _ _ => rfl⟩
  have hDz : ∀ a i, D a (z i) = if a = i then 1 else 0 := by
    intro a i
    rw [hD, ← hbz, Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply]
    simp [eq_comm]
  have h_loc_16179 : ∀ w ∈ X.exists_chart_for_parameter_fiber b, ∀ i, D i w ∈ X.localRing_1 b q := by
    intro w hw i
    obtain ⟨c, commute_adjoin_of_commute_pow, h⟩ := hc w hw
    rw [hD, h, map_sum]
    simp_rw [map_smul, ← hD, hDz]
    simpa using commute_adjoin_of_commute_pow i
  refine ⟨D, ⟨hDz, fun w => ?_⟩, ?_⟩
  · refine (exists_common_pullback_ring.sum_repr (KaehlerDifferential.D L K w)).symm.trans
      (Finset.sum_congr rfl fun i _ => ?_)
    rw [hbz, hD, Module.Basis.coord_apply]
  · rintro p hpq i w ⟨s, hs, hlo_119⟩
    have hs0 := coe_ne_zero_of_not_mem_prime_2 hs
    have key : D i w = (s : K)⁻¹ * (D i ((s : K) * w) - w * D i (s : K)) := by
      rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      field_simp
      ring
    have hw : w ∈ exists_column_choice_for_det_product p := ⟨s, hs, hlo_119⟩
    rw [key]
    exact mem_of_uniform_section_bounds.1 ((exists_column_choice_for_det_product p).mul_mem (inv_mem_local_ring hs) ((exists_column_choice_for_det_product p).sub_mem
      (local_ring_antitone_1 hpq (h_loc_16179 _ hlo_119 i))
      ((exists_column_choice_for_det_product p).mul_mem hw (local_ring_antitone_1 hpq (h_loc_16179 _ s.2 i)))))

end w_arith.ValuedFieldExtensions_1
