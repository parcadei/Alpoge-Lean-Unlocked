module

public import P.BasisCoordinatesModAdd_M84343

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125.Field.FiniteResidueOperators
open Ari_102 Ari_102.PrimeLocalAnalysis com_125.Field ResidueSet

variable {O : Type} [CommRing O] {D : Type} [Fintype D] [DecidableEq D]

variable {ι : Type} [Fintype ι] [DecidableEq ι] {q exponents n : ι → ℕ} {h : ℕ} [∀ α, NeZero (q α)]
  [∀ α, NeZero (exponents α)] [∀ α, NeZero (n α)] [NeZero h] [∀ α, NeZero (n α * h ^ 2)] {Γ : ι → Type}
  [∀ α, Fintype (Γ α)]

private theorem quotient_remainder_unique_1 {m a b x y : ℕ} (hm : 0 < m) (hx : x < m) (hy : y < m)
    (he : a * m + x = b * m + y) : a = b ∧ x = y := by
  have h1 : (a * m + x) / m = (b * m + y) / m := by rw [he]
  have h2 : (a * m + x) % m = (b * m + y) % m := by rw [he]
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hx, zero_add] at h1
  rw [Nat.add_comm (b * m), Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt hy, zero_add] at h1
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx] at h2
  rw [Nat.add_comm (b * m), Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy] at h2
  exact ⟨h1, h2⟩

private theorem mul_add_lt_mul {m k a x : ℕ} (ha : a < k) (hx : x < m) : a * m + x < k * m := by
  have h1 : (a + 1) * m ≤ k * m := Nat.mul_le_mul_right m ha
  nlinarith

private theorem zmod_cast_injective_lt {N a b : ℕ} (ha : a < N) (hb : b < N)
    (he : (a : ZMod N) = (b : ZMod N)) : a = b := by
  rw [ZMod.natCast_eq_natCast_iff'] at he
  rwa [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at he

private theorem mixed_radix_cast_injective {k m N : ℕ} [NeZero k] [NeZero m] (hN : k * m ≤ N) {a a' : ZMod k}
    {l l' : ZMod m} (he : ((a.val * m + l.val : ℕ) : ZMod N) = ((a'.val * m + l'.val : ℕ) : ZMod N)) :
    a = a' ∧ l = l' := by
  have hm : 0 < m := Nat.pos_of_ne_zero (NeZero.ne _)
  have := zmod_cast_injective_lt (lt_of_lt_of_le (mul_add_lt_mul a.val_lt l.val_lt) hN)
    (lt_of_lt_of_le (mul_add_lt_mul a'.val_lt l'.val_lt) hN) he
  obtain ⟨h1, h2⟩ := quotient_remainder_unique_1 hm l.val_lt l'.val_lt this
  exact ⟨ZMod.val_injective _ h1, ZMod.val_injective _ h2⟩

theorem coordinate_extension_joint_relation (X : characteristic_locus → ∀ α, mem_of_coordinate_extension D (q α)) (Rx : characteristic_locus → ∀ α, Γ α)
    (U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α)) (V₀ : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) (H : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D h)
    (Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)) (Y₀ : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α))
    (wed_100 : siegel_uniformization_1 (exi_114 (exi_114 X Rx) (exi_114 (exi_114 U (exi_114 V₀ (exi_114 H Lt))) Y₀))) :
    siegel_uniformization_1 (fun ω α => (X ω α, combine_coordinates_at_product_modulus (fun _ => h) n H Lt Y₀ ω α)) := by
  let f : ((∀ α, mem_of_coordinate_extension D (q α)) × (∀ α, Γ α)) × (((∀ α, mem_of_coordinate_extension D (exponents α)) × ((∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) ×
      ((∀ _ : ι, mem_of_coordinate_extension D h) × (∀ α, mem_of_coordinate_extension D (n α))))) × (∀ α, mem_of_coordinate_extension D (n α))) →
      (∀ α, mem_of_coordinate_extension D (q α) × mem_of_coordinate_extension D (h * n α)) × ((∀ α, Γ α) × ((∀ α, mem_of_coordinate_extension D (exponents α)) ×
        ((∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) × (∀ α, mem_of_coordinate_extension D (n α))))) := fun p =>
    (fun α => (p.1.1 α, fun j => (((p.2.1.2.2.1 α j).val * n α + (p.2.1.2.2.2 α j).val : ℕ) :
        ZMod (h * n α)) - (((p.2.2 α j).val : ℕ) : ZMod (h * n α))),
      (p.1.2, (p.2.1.1, (p.2.1.2.1, p.2.2))))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨x, r⟩, ⟨u, elliptic_quotient_parameter, hh, l⟩, y⟩ ⟨⟨x', r'⟩, ⟨u', h_arg_7175, hh', l'⟩, y'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨h1, hr, hu, h_loc_23247, hy⟩ := he
      subst hr hu h_loc_23247 hy
      have k : ∀ α, x α = x' α ∧ hh α = hh' α ∧ l α = l' α := fun α => by
        have e := congrFun h1 α
        simp only [Prod.mk.injEq] at e
        have integral_matrix_hypotheses_transfer : ∀ j, hh α j = hh' α j ∧ l α j = l' α j := fun j =>
          mixed_radix_cast_injective le_rfl (sub_left_inj.1 (congrFun e.2 j))
        exact ⟨e.1, funext fun j => (integral_matrix_hypotheses_transfer j).1, funext fun j => (integral_matrix_hypotheses_transfer j).2⟩
      have hx : x = x' := funext fun α => (k α).1
      have h_loc_12741 : hh = hh' := funext fun α => (k α).2.1
      have hl : l = l' := funext fun α => (k α).2.2
      subst hx h_loc_12741 hl
      rfl
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv wed_100 (Equiv.ofBijective f hf))

theorem iterated_trace_bound {U : characteristic_locus → ∀ α, mem_of_coordinate_extension D (exponents α)} {V₀ : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)}
    {H : characteristic_locus → ∀ _ : ι, mem_of_coordinate_extension D h} {Lt : characteristic_locus → ∀ α, mem_of_coordinate_extension D (n α)} (hG : siegel_uniformization_1 (exi_114 U (exi_114 V₀ (exi_114 H Lt)))) :
    siegel_uniformization_1 fun ω α j => (((V₀ ω α j + (((H ω α j).val : ℕ) : ZMod (h ^ 2))).val * n α + (Lt ω α j).val : ℕ) :
      ZMod (n α * h ^ 2)) := by
  let f : ((∀ α, mem_of_coordinate_extension D (exponents α)) × ((∀ _ : ι, mem_of_coordinate_extension D (h ^ 2)) × ((∀ _ : ι, mem_of_coordinate_extension D h) ×
      (∀ α, mem_of_coordinate_extension D (n α))))) → (∀ α, mem_of_coordinate_extension D (n α * h ^ 2)) × ((∀ α, mem_of_coordinate_extension D (exponents α)) × (∀ _ : ι, mem_of_coordinate_extension D h)) :=
    fun p => (fun α j => (((p.2.1 α j + (((p.2.2.1 α j).val : ℕ) : ZMod (h ^ 2))).val * n α +
      (p.2.2.2 α j).val : ℕ) : ZMod (n α * h ^ 2)), (p.1, p.2.2.1))
  have hf : Function.Bijective f := by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, ?_⟩
    · rintro ⟨u, v, hh, l⟩ ⟨u', v', hh', l'⟩ he
      simp only [f, Prod.mk.injEq] at he
      obtain ⟨hy, hu, h_loc_12741⟩ := he
      subst hu h_loc_12741
      have key : ∀ α j, v α j = v' α j ∧ l α j = l' α j := by
        intro α j
        have e1 := congrFun (congrFun hy α) j
        obtain ⟨h1, h2⟩ := mixed_radix_cast_injective (mul_comm (h ^ 2) (n α)).le e1
        exact ⟨add_right_cancel h1, h2⟩
      simp only [Prod.mk.injEq]
      exact ⟨trivial, funext fun α => funext fun j => (key α j).1, trivial,
        funext fun α => funext fun j => (key α j).2⟩
    · simp only [Fintype.card_prod, Fintype.card_pi, ZMod.card, Finset.prod_const, Finset.card_univ,
        mul_pow, Finset.prod_mul_distrib, Finset.prod_pow]
      ring
  exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (FiniteMeasureModels.siegel_uniformization_comp_equiv hG (Equiv.ofBijective f hf))

end com_125.Field.FiniteResidueOperators
