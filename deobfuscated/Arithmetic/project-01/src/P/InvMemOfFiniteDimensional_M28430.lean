module
public import P.LiftOfValuationAndNonresonance_M38405
public import Mathlib.FieldTheory.Galois.Basic

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Dual.fixed_field_compositum_condition

open Module

theorem inv_mem_of_finite_dimensional {K Φ : Type} [Field K] [Field Φ] [Algebra K Φ] (V : Submodule K Φ)
    [FiniteDimensional K V] (hmul : ∀ z w, z ∈ V → w ∈ V → z * w ∈ V) (h1 : (1 : Φ) ∈ V) {z : Φ} (hz : z ∈ V) :
    z⁻¹ ∈ V := by
  by_cases h0 : z = 0
  · rw [h0, inv_zero]
    exact V.zero_mem
  let m : V →ₗ[K] V := (LinearMap.mulLeft K z).restrict fun w hw => hmul z w hz hw
  have hinj : Function.Injective m := by
    intro u v huv
    have h := congrArg Subtype.val huv
    simp only [m, LinearMap.restrict_apply, LinearMap.mulLeft_apply] at h
    exact Subtype.ext (mul_left_cancel₀ h0 h)
  obtain ⟨w, hw⟩ := (LinearMap.injective_iff_surjective.1 hinj) ⟨1, h1⟩
  have hw' : z * w = 1 := congrArg Subtype.val hw
  rw [inv_eq_of_mul_eq_one_right hw']
  exact w.2

end w_arith.AbelianHeights_1.Dual.fixed_field_compositum_condition

namespace w_arith.AbelianHeights_1.Dual

open Module fixed_field_compositum_condition

public theorem auxiliary_criterion : auxiliary_hypothesis_9 := by
  intro hfix hmaps E H _ _ _ _ Θ Φ _ _ i₁ i₂ G G' y height_bound_prod hy
  classical
  obtain ⟨h_loc_10762, h_loc_1670⟩ := hfix E H Θ
  have exc_101 : ∀ x, Θ.t 0 x = x := fun x => (Θ.t 0).injective (by rw [← Θ.period_condition_add, add_zero])
  obtain ⟨K₁, hK₁⟩ := h_loc_10762 G
  obtain ⟨K₂, hK₂⟩ := h_loc_10762 G'
  have h_loc_12987 : ∀ (K : IntermediateField base_field E) (S : AddSubgroup H), Θ.subgroup_embedding_condition S K.val →
      ∀ x, x ∈ K ↔ ∀ a ∈ S, Θ.t a x = x := by
    intro K S hK x
    rw [← hK x]
    exact ⟨fun h => ⟨⟨x, h⟩, rfl⟩, by rintro ⟨k, rfl⟩; exact k.2⟩
  have exists_weighted_homogeneous_monic_relation : ∀ (K : IntermediateField base_field E) (S : AddSubgroup H), Θ.subgroup_embedding_condition S K.val →
      FiniteDimensional K E ∧ finrank K E = Nat.card S := by
    intro K S hK
    have hbot : Θ.subgroup_embedding_condition ⊥ (AlgHom.id base_field E) := by
      intro x
      simp only [AlgHom.coe_id, Set.range_id, Set.mem_univ, true_iff]
      intro a ha
      rw [AddSubgroup.mem_bot.1 ha]
      exact exc_101 x
    obtain ⟨h1, h2, -⟩ := h_loc_1670 K E ⊥ S (AlgHom.id base_field E) K.val bot_le hbot hK fun x => rfl
    exact ⟨h1, by rw [h2, AddSubgroup.relIndex_bot_left]⟩
  obtain ⟨h_loc_14115, hn₁⟩ := exists_weighted_homogeneous_monic_relation K₁ G hK₁
  obtain ⟨h_loc_17712, hn₂⟩ := exists_weighted_homogeneous_monic_relation K₂ G' hK₂
  set Φ' := IntermediateField.adjoin base_field
    (i₁ '' {x | ∀ a ∈ G, Θ.t a x = x} ∪ i₂ '' {x | ∀ b ∈ G', Θ.t b x = x}) with h_analytic_55
  have hi₁ : ∀ k : K₁, i₁ k ∈ Φ' := fun k =>
    IntermediateField.subset_adjoin _ _ (Or.inl ⟨k, (h_loc_12987 K₁ G hK₁ k).1 k.2, rfl⟩)
  have hi₂ : ∀ k : K₂, i₂ k ∈ Φ' := fun k =>
    IntermediateField.subset_adjoin _ _ (Or.inr ⟨k, (h_loc_12987 K₂ G' hK₂ k).1 k.2, rfl⟩)
  let b₁ := Module.finBasis K₁ E
  let b₂ := Module.finBasis K₂ E
  let gen : Fin (finrank K₁ E) × Fin (finrank K₂ E) → Φ := fun p => i₁ (b₁ p.1) * i₂ (b₂ p.2)
  set V : Submodule Φ' Φ := Submodule.span Φ' (Set.range gen) with hV
  have h_loc_883 : ∀ x x' : E, i₁ x * i₂ x' ∈ V := by
    intro x x'
    rw [← b₁.sum_repr x, ← b₂.sum_repr x', map_sum, map_sum, Finset.sum_mul_sum]
    refine Submodule.sum_mem _ fun k _ => Submodule.sum_mem _ fun l _ => ?_
    have hc : i₁ ((b₁.repr x k : K₁) : E) * i₂ ((b₂.repr x' l : K₂) : E) ∈ Φ' := mul_mem (hi₁ _) (hi₂ _)
    have he : i₁ (b₁.repr x k • b₁ k) * i₂ (b₂.repr x' l • b₂ l) = (⟨_, hc⟩ : Φ') • gen (k, l) := by
      simp only [Algebra.smul_def, IntermediateField.algebraMap_apply, map_mul, gen]
      ring
    rw [he]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(k, l), rfl⟩)
  have h_loc_23438 : (1 : Φ) ∈ V := by simpa using h_loc_883 1 1
  have h_mem_2025 : ∀ z w, z ∈ V → w ∈ V → z * w ∈ V := by
    intro z w hz hw
    have hle : V * V ≤ V := by
      rw [hV, Submodule.span_mul_span, Submodule.span_le]
      rintro _ ⟨_, ⟨p, rfl⟩, _, ⟨q, rfl⟩, rfl⟩
      have h : gen p * gen q = i₁ (b₁ p.1 * b₁ q.1) * i₂ (b₂ p.2 * b₂ q.2) := by
        simp only [gen, map_mul]
        ring
      show gen p * gen q ∈ _
      rw [h]
      exact h_loc_883 _ _
    exact hle (Submodule.mul_mem_mul hz hw)
  haveI : FiniteDimensional Φ' V := FiniteDimensional.span_of_finite Φ' (Set.finite_range gen)
  let W : Subfield Φ :=
    { carrier := V
      mul_mem' := fun hz hw => h_mem_2025 _ _ hz hw
      one_mem' := h_loc_23438
      add_mem' := fun hz hw => V.add_mem hz hw
      zero_mem' := V.zero_mem
      neg_mem' := fun hz => V.neg_mem hz
      inv_mem' := fun z hz => inv_mem_of_finite_dimensional V h_mem_2025 h_loc_23438 hz }
  have szp_100 : ∀ z : Φ, z ∈ V := by
    intro z
    obtain ⟨-, -, nonvanishing_on_closed_ball_of_frequently⟩ := height_bound_prod
    have hz : z ∈ (⊤ : Subfield Φ) := Subfield.mem_top z
    rw [← nonvanishing_on_closed_ball_of_frequently] at hz
    refine (Subfield.closure_le (t := W)).2 ?_ hz
    rintro _ (⟨x, rfl⟩ | ⟨x, rfl⟩)
    · show _ ∈ V
      simpa using h_loc_883 1 x
    · show _ ∈ V
      simpa using h_loc_883 x 1
  have htop : V = ⊤ := eq_top_iff.2 fun z _ => szp_100 z
  haveI : FiniteDimensional Φ' Φ := Module.Finite.equiv (LinearEquiv.ofTop V htop)
  have h_le_3197 : finrank Φ' Φ ≤ Nat.card G * Nat.card G' := by
    rw [← (LinearEquiv.ofTop V htop).finrank_eq]
    calc finrank Φ' V ≤ Fintype.card (Fin (finrank K₁ E) × Fin (finrank K₂ E)) := finrank_range_le_card gen
      _ = Nat.card G * Nat.card G' := by simp [hn₁, hn₂]
  choose τ hτ using fun p : G × G' => hmaps E E Φ i₁ i₂ height_bound_prod (Θ.t p.1) (Θ.t p.2)
  have huniq : ∀ p (σ : Φ ≃ₐ[base_field] Φ), (∀ x, σ (i₁ x) = i₁ (Θ.t p.1 x)) → (∀ x, σ (i₂ x) = i₂ (Θ.t p.2 x)) →
      σ = τ p := fun p σ h1 h2 => (hτ p).2 σ ⟨h1, h2⟩
  let φ : Multiplicative (G × G') →* (Φ ≃ₐ[base_field] Φ) :=
    { toFun := fun p => τ p.toAdd
      map_one' := (huniq _ 1 (fun x => by simp [exc_101]) fun x => by simp [exc_101]).symm
      map_mul' := fun p q => (huniq _ _ (fun x => by simp [Θ.period_condition_add, (hτ _).1.1])
        fun x => by simp [Θ.period_condition_add, (hτ _).1.2]).symm }
  have period_pairing_add_left_1 : ∀ c d : H, (∀ x, Θ.t c x = Θ.t d x) → c = d := by
    intro c d h
    have h0 : c - d = 0 := Θ.faithful _ fun x => (Θ.t d).injective (by rw [← Θ.period_condition_add, add_sub_cancel]; exact h x)
    exact sub_eq_zero.1 h0
  have hinj : Function.Injective φ := by
    intro p q hpq
    have hpq' : τ p.toAdd = τ q.toAdd := hpq
    have h1 : ∀ x, i₁ (Θ.t (p.toAdd.1 : H) x) = i₁ (Θ.t (q.toAdd.1 : H) x) := fun x => by
      rw [← (hτ _).1.1, ← (hτ _).1.1, hpq']
    have h2 : ∀ x, i₂ (Θ.t (p.toAdd.2 : H) x) = i₂ (Θ.t (q.toAdd.2 : H) x) := fun x => by
      rw [← (hτ _).1.2, ← (hτ _).1.2, hpq']
    exact Multiplicative.toAdd.injective (Prod.ext (Subtype.ext (period_pairing_add_left_1 _ _ fun x => (i₁ : E →+* Φ).injective (h1 x)))
      (Subtype.ext (period_pairing_add_left_1 _ _ fun x => (i₂ : E →+* Φ).injective (h2 x))))
  let Γ := φ.range
  haveI : Finite Γ := Finite.of_surjective (fun p => (⟨φ p, p, rfl⟩ : Γ)) (by rintro ⟨_, p, rfl⟩; exact ⟨p, rfl⟩)
  haveI : Fintype Γ := Fintype.ofFinite Γ
  have h_loc_13985 : Fintype.card Γ = Nat.card G * Nat.card G' := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (MonoidHom.ofInjective hinj).toEquiv]
    exact Nat.card_prod _ _
  have h_mem_2487 : finrank (IntermediateField.fixedField Γ) Φ = Fintype.card Γ := FixedPoints.finrank_eq_card Γ Φ
  have hle : Φ' ≤ IntermediateField.fixedField Γ := by
    rw [h_analytic_55, IntermediateField.adjoin_le_iff]
    rintro _ (⟨x, hx, rfl⟩ | ⟨x, hx, rfl⟩)
    · have hx' : ∀ a ∈ G, Θ.t a x = x := hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨p, rfl⟩
      rw [show φ p = τ p.toAdd from rfl, (hτ _).1.1, hx' _ (p.toAdd.1).2]
    · have hx' : ∀ b ∈ G', Θ.t b x = x := hx
      rw [SetLike.mem_coe, IntermediateField.mem_fixedField_iff]
      rintro _ ⟨p, rfl⟩
      rw [show φ p = τ p.toAdd from rfl, (hτ _).1.2, hx' _ (p.toAdd.2).2]
  have h_mem_1621 : y ∈ IntermediateField.fixedField Γ := by
    rw [IntermediateField.mem_fixedField_iff]
    rintro _ ⟨p, rfl⟩
    exact hy (τ p.toAdd) _ (p.toAdd.1).2 _ (p.toAdd.2).2 (hτ _).1.1 (hτ _).1.2
  have heq : Φ' = IntermediateField.fixedField Γ :=
    IntermediateField.eq_of_le_of_finrank_le' hle (by rw [h_mem_2487, h_loc_13985]; exact h_le_3197)
  rw [heq]
  exact h_mem_1621

end w_arith.AbelianHeights_1.Dual
