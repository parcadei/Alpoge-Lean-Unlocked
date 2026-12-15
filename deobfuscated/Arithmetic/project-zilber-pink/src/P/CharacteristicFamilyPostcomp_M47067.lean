module
public import P.FlatUltrafilterModel_M04735
public import P.ExistsLipschitzRemainder_M12605
public import P.EntropyLeOfObservable_M67268
public import P.PrimePowerLiftConditionReindex_M74183
public import P.ExistsUniformTraceBound_M17797
public import P.ExistsUniformAdjointResidualBound_M84161
public import P.EventFunctionalMono_M01722
public import P.BoundedParameterSetOfLoc_M68071
public import P.ExistsUniformApproximationExponent_M63189

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

theorem padic_coefficient_pi {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
    [∀ α, Fintype (Δ α)] {f : ∀ α, Γ α → Δ α} (hf : ∀ α, padic_coefficient_condition (f α)) :
    padic_coefficient_condition (fun (x : ∀ α, Γ α) α => f α (x α)) := by
  intro c
  have e : {a : ∀ α, Γ α // (fun α => f α (a α)) = c} ≃ ∀ α, {b : Γ α // f α b = c α} :=
    (Equiv.subtypeEquivRight fun a => funext_iff).trans (Equiv.subtypePiEquivPi (p := fun α b => f α b = c α))
  rw [Nat.card_congr e, Nat.card_pi, Fintype.card_pi, Fintype.card_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun α _ => hf α (c α)

theorem padic_coefficient_div_cast {q Ω v : ℕ} [NeZero q] [NeZero v] (hq : q = Ω * v) :
    padic_coefficient_condition (fun x : ZMod q => (((x.val / Ω : ℕ)) : ZMod v)) := by
  intro c
  have h_mem_2487 : 0 < Ω := by
    rcases Nat.eq_zero_or_pos Ω with h | h
    · exact absurd (by rw [hq, h, zero_mul]) (NeZero.ne q)
    · exact h
  have h_le_1258 : c.val < v := ZMod.val_lt c
  have hlt : ∀ k < Ω, c.val * Ω + k < q := fun k hk => by
    rw [hq]; nlinarith
  have e : {a : ZMod q // (((a.val / Ω : ℕ)) : ZMod v) = c} ≃ Fin Ω :=
    { toFun := fun a => ⟨a.1.val % Ω, Nat.mod_lt _ h_mem_2487⟩
      invFun := fun k => ⟨((c.val * Ω + k.val : ℕ) : ZMod q), by
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_div_right _ _ h_mem_2487,
          Nat.div_eq_of_lt k.2, zero_add, ZMod.natCast_zmod_val]⟩
      left_inv := fun a => by
        obtain ⟨a, ha⟩ := a
        apply Subtype.ext
        have hav : a.val / Ω < v := by
          rw [Nat.div_lt_iff_lt_mul h_mem_2487, mul_comm, ← hq]; exact ZMod.val_lt a
        have hc : c.val = a.val / Ω := by
          rw [← ha, ZMod.val_natCast_of_lt hav]
        show ((c.val * Ω + a.val % Ω : ℕ) : ZMod q) = a
        rw [hc, Nat.div_add_mod', ZMod.natCast_zmod_val]
      right_inv := fun k => by
        apply Fin.ext
        show (((c.val * Ω + k.val : ℕ) : ZMod q)).val % Ω = k.val
        rw [ZMod.val_natCast_of_lt (hlt k.val k.2), Nat.add_comm, Nat.add_mul_mod_self_right,
          Nat.mod_eq_of_lt k.2] }
  rw [Nat.card_congr e, Nat.card_fin, ZMod.card, ZMod.card, hq]

theorem characteristic_family_postcomp {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z)
    (f : ∀ α, Γ α → Δ α) : joint_observable_condition fun α => f α ∘ Z α := by
  obtain ⟨g, I, hd, hI⟩ := h.exists_reindex_disjoint_dependencies
  have hloc : ∀ α, Loc (f α ∘ Z α) := fun α => (h.1 α).comp (f α)
  have h1 : joint_observable_condition fun α => prime_power_lift_condition_reindex g (f α ∘ Z α) := by
    refine independent_of_disjoint_dependencies (I := I) (fun α => ?_) hd
    intro x y hxy
    exact congrArg (f α) (hI α hxy)
  refine ⟨hloc, fun c => ?_⟩
  have key := h1.2 c
  have exi_115 : Loc fun ω => ∀ α, (f α ∘ Z α) ω = c α :=
    (Loc.wei_100 hloc).comp (fun y : ∀ α, Δ α => ∀ α, y α = c α)
  rw [show (fun ω => ∀ α, prime_power_lift_condition_reindex g (f α ∘ Z α) ω = c α) = prime_power_lift_condition_reindex g (fun ω => ∀ α, (f α ∘ Z α) ω = c α) from rfl,
    frame_matrix_reindex_eq g exi_115] at key
  rw [key]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [show (fun ω => prime_power_lift_condition_reindex g (f α ∘ Z α) ω = c α) = prime_power_lift_condition_reindex g (fun ω => (f α ∘ Z α) ω = c α) from rfl]
  exact frame_matrix_reindex_eq g (show Loc fun ω => (f α ∘ Z α) ω = c α from (hloc α).comp (fun y => y = c α))

end com_125
