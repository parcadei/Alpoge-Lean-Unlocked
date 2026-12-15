import P.DisjointAverageNormDistBounds_M26994
import P.ExistsFiniteFiberOffExceptionalSet_M85140

namespace w_arith.IntermediateFieldIndependence_2.SubmoduleSystem

open Module
open scoped Classical NNReal

theorem valuation_basis_condition_4 : valued_basis_condition_1 := by
  intro cl sk ev L _ S ε E γ T hε hγ hT h1 h2
  obtain ⟨t, ht, ho, hp, hc⟩ := exists_involution_transversal S.adj_100 S.filtration_data_of_injective_cast (fun β h => S.adjoint_mem_iff.2 h) (fun β _ => S.pointwise_refl_eq_1 β)
    (fun β h => S.mem_moved_set_iff_1.1 h) (fun β => β.1 ∉ T) fun β h => (em (β.1 ∈ T)).symm.imp_right (hT β h)
  have reg : ∀ β ∈ S.filtration_data_of_injective_cast, ∀ q : galois_double_theta_translate L (E β.1), β.2.finrank_le_sum_local_contributions 0 (q.1 * γ β) := fun β h q => by
    simpa using β.2.place_bound_const_mul cl.intermediate_field_polynomial_condition_holds_6 ((cl.algebraic_extension_condition_1 _ _ _ _).1 q.2 β.2) (Or.inr (hγ β h).2.ge)
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : (∀ i, galois_double_theta_translate L (E i)) →ₗ[L] t → L, ∀ q β,
      Φ q β = β.1.2.val (q β.1.1 * γ β) - ε * (S.adj_100 β).2.val (q (S.adj_100 β).1 * γ (S.adj_100 β)) := ⟨
    { toFun := fun q β => β.1.2.val (q β.1.1 * γ β) - ε * (S.adj_100 β).2.val (q (S.adj_100 β).1 * γ (S.adj_100 β))
      map_add' := fun q q' => funext fun β => by
        have a := fun δ h => Place_1.has_value_at_add _ cl.intermediate_field_polynomial_condition_holds_6 cl.to_add_valuation_1 cl.field_algebra_condition cl.field_extension_condition_31 (reg δ h (q _)) (reg δ h (q' _))
        simp only [Pi.add_apply, Submodule.coe_add, add_mul, a _ (ht β.2), a _ (S.adjoint_mem_iff.2 (ht β.2))]
        ring
      map_smul' := fun c q => funext fun β => by
        have a := fun δ h => Place_1.exists_integral_fraction_of_valuation_le_one _ cl c (reg δ h (q _))
        simp only [Pi.smul_apply, Submodule.coe_smul, smul_mul_assoc, a _ (ht β.2), a _ (S.adjoint_mem_iff.2 (ht β.2)),
          RingHom.id_apply, smul_eq_mul]
        ring }, fun _ _ => rfl⟩
  let ι : (∀ i, galois_double_theta_translate L (E i)) →ₗ[L] ∀ i, S.K i := .pi fun i => (galois_double_theta_translate L (E i)).subtype ∘ₗ .proj i
  have inj : Function.Injective ι := fun q q' h => funext fun i => Subtype.ext (congrFun h i)
  have ker : S.ReciprocalAffineCharts ε E γ = (LinearMap.ker Φ).map ι := by
    ext q
    refine ⟨fun h => ⟨fun i => ⟨q i, h.1 i⟩, funext fun β => (hΦ _ _).trans (sub_eq_zero.2 (h.2 β (ht β.2))), rfl⟩,
      ?_⟩
    rintro ⟨q, hq, rfl⟩
    have h0 : ∀ β ∈ t, β.2.val (q β.1 * γ β) = ε * (S.adj_100 β).2.val (q (S.adj_100 β).1 * γ (S.adj_100 β)) := fun β c =>
      sub_eq_zero.1 ((hΦ q ⟨β, c⟩).symm.trans (congrFun (LinearMap.mem_ker.1 hq) _))
    refine ⟨fun i => (q i).2, fun β hβ => ?_⟩
    change β.2.val (q β.1 * γ β) = ε * (S.adj_100 β).2.val (q (S.adj_100 β).1 * γ (S.adj_100 β))
    by_cases c : β ∈ t
    · exact h0 β c
    · rw [h0 (S.adj_100 β) (by simpa [c] using ho β hβ), S.pointwise_refl_eq_1, ← mul_assoc, hε, one_mul]
  have on : LinearMap.range Φ = ⊤ := LinearMap.range_eq_top.2 fun c => by
    have : ∀ i, ∃ q ∈ galois_double_theta_translate L (E i), ∀ P, ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast →
        P.val (q * γ ⟨i, P⟩) = if h : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ t then c ⟨_, h⟩ else 0 := fun i => by
      by_cases hi : i ∈ T
      · refine ⟨0, zero_mem _, fun P _ => ?_⟩
        rw [dif_neg fun h => hp _ h hi, zero_mul, P.place_val_eq_zero_iff cl (P.local_contribution_bound_zero 0)]
        exact P.local_contribution_bound_zero 1
      · obtain ⟨Z, int_109, cd⟩ : ∃ Z : Finset (Place_1 L (S.K i)), (∀ P, P ∈ Z ↔ ⟨i, P⟩ ∈ S.filtration_data_of_injective_cast) ∧ Z.card = S.val i := by
          refine ⟨S.filtration_data_of_injective_cast.preimage (@Sigma.mk _ (fun i => Place_1 L (S.K i)) i) sigma_mk_injective.injOn,
            fun P => Finset.mem_preimage, ?_⟩
          rw [Finset.card_preimage, FiniteFieldFamily.val]
          exact congrArg Finset.card (Finset.ext fun β => by simp [Set.range_sigmaMk])
        have spe_100 := (sk L S).1 i
        have finite_prime_condition_of_max_valuation_diff := h2 i hi
        obtain ⟨q, hq, h⟩ := ev L _ (E i) Z (fun P => γ ⟨i, P⟩)
          (fun P => if h : (⟨i, P⟩ : S.monodromy_comparison_condition) ∈ t then c ⟨_, h⟩ else 0) (fun P h => hγ ⟨i, P⟩ ((int_109 P).1 h)) (by omega)
        exact ⟨q, hq, fun P hP => h P ((int_109 P).2 hP)⟩
    choose q hq h using this
    refine ⟨fun i => ⟨q i, hq i⟩, funext fun β => ?_⟩
    rw [hΦ, h _ _ (ht β.2), h _ _ (S.adjoint_mem_iff.2 (ht β.2)), dif_pos β.2, dif_neg ((ho _ (ht β.2)).1 β.2), mul_zero,
      sub_zero]
  have := fun i => cl.field_algebra_condition_18 L _ (E i)
  have e1 := Φ.finrank_range_add_finrank_ker
  rw [on, finrank_top, finrank_pi, Fintype.card_coe, finrank_pi_fintype] at e1
  rw [ker, Submodule.span_eq, ← (Submodule.equivMapOfInjective ι inj _).finrank_eq]
  have e2 : ∀ i, 2 * (E i).finrank_adjoin_le_card_of_galois_labels - S.d i = 2 * finrank L (galois_double_theta_translate L (E i)) - S.val i := fun i => by
    have spe_100 := (sk L S).1 i
    rw [cl.field_algebra_condition_16 L _ (E i) ((em (i ∈ T)).elim (h1 i) fun h => by have := h2 i h; omega)]
    omega
  rw [Finset.sum_congr rfl fun i _ => e2 i, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Nat.cast_sum, ← Nat.cast_sum,
    S.value_sum_eq_sup_of_inj_on]
  omega

end w_arith.IntermediateFieldIndependence_2.SubmoduleSystem
