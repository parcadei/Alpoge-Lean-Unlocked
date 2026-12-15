import P.ModelLiftingPrinciples_M25476

noncomputable section

namespace w_arith.uniform_bombieri_lang

open w_arith.ValuedFieldExtensions_1

theorem wedge_smul_eval {L K : Type} [Field L] [Field K] [Algebra L K] {p : ℕ} (m : ℕ)
    (a f : K) (τ : Fin p → K) :
    exists_branched_fibers_and_pullback m (a • V.SchemeSetting_1.wedgeD_1 L p τ) f = exists_joint_modular_model L m τ (f * a ^ m) := by
  have h := (PiTensorProduct.tprod K :
    MultilinearMap K (fun _ : Fin m => ⋀[K]^p Ω[K⁄L]) _).map_smul_univ
    (fun _ => a) (fun _ => V.SchemeSetting_1.wedgeD_1 L p τ)
  beta_reduce at h
  simp only [exists_branched_fibers_and_pullback, exists_joint_modular_model]
  rw [h, Finset.prod_const, Finset.card_univ, Fintype.card_fin, smul_smul]

theorem natural_field_condition_1 : field_exponent_bound := by
  intro centre prime_valuation_condition_13 number_field_valuation_condition_holds_7 valuation_condition_of_geometric_reduction field_valuation_condition_8 L K _ _ _ _ X Δ n hΔ
  have : CharZero L := (algebraMap L ℂ).charZero
  rw [(number_field_valuation_condition_holds_7 L K X Δ n hΔ).1]
  apply not_congr
  constructor
  · rintro ⟨p, m, τ, f, hp, hind, h_le_902⟩
    exact ⟨p, m, V.SchemeSetting_1.wedgeD_1 L p τ, f, hp, hind, h_le_902⟩
  · rintro ⟨p, m, ω, f, hp, hind, h_le_902⟩
    have exh_100 : ∀ i (O : ValuationSubring K), (∀ a : L, algebraMap L K a ∈ O) →
        regular_pluriform_at O (exists_branched_fibers_and_pullback m ω (f i)) := by
      intro i O hO
      obtain ⟨b, q, hq, hsub⟩ := centre L K X O hO
      obtain ⟨z, ι, eventually_det_norm_controls_sum, hT⟩ := h_le_902 i b q hq
      exact (field_valuation_condition_8 L K p m O _).2 X Δ hO
        (prime_valuation_condition_13 L K X Δ n p m b q z ι _ O hΔ.2.2.1 eventually_det_norm_controls_sum hT hsub)
    obtain ⟨a, ha⟩ := valuation_condition_of_geometric_reduction L K p m ω f ⟨X⟩ hind exh_100
    have key : ∀ i, exists_branched_fibers_and_pullback m ω (f i) = exists_joint_modular_model L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m) :=
      fun i => by rw [ha]; exact wedge_smul_eval m a (f i) _
    have h_loc_24996 : (fun i => exists_joint_modular_model L m (fun j : Fin p => f j.succ / f 0) (f i * a ^ m)) =
        fun i => exists_branched_fibers_and_pullback m ω (f i) := funext fun i => (key i).symm
    refine ⟨p, m, fun j : Fin p => f j.succ / f 0, fun i => f i * a ^ m, hp, ?_, ?_⟩
    · rw [h_loc_24996]
      exact hind
    · intro i b q hq
      obtain ⟨z, ι, eventually_det_norm_controls_sum, hT⟩ := h_le_902 i b q hq
      exact ⟨z, ι, eventually_det_norm_controls_sum, key i ▸ hT⟩

end w_arith.uniform_bombieri_lang
