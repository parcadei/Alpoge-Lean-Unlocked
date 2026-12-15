module
public import P.ShadowVariableSupport_M66704

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field
open Fintype (card)

namespace PolynomialSupport_3

theorem effective_form_bound_mono {g g' : ℕ} {α : Type} {P : MvPolynomial α ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

theorem bounded_rename_of_le {g : ℕ} {α β : Type} {f : α → β} (hf : Function.Injective f) {P : MvPolynomial α ℤ}
    (hP : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans hP.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa only [coeff_rename_mapDomain f hf] using hP.2

theorem alg_of_size_reindex {g : ℕ} {τ τ' K : Type} [CommRing K] {y : τ → K} {y' : τ' → K} {x : K}
    (e : τ' ≃ τ) (hy : ∀ p, y' p = y (e p)) (hx : Alg_102 g y x) : Alg_102 g y' x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  have hinj : Function.Injective (Option.map e.symm) := Option.map_injective e.symm.injective
  refine ⟨rename (Option.map e.symm) H, ?_, bounded_rename_of_le hinj hb, ?_⟩
  · exact fun h => hH (rename_injective _ hinj (by rw [h, map_zero]))
  · rw [aeval_rename]
    convert hz using 3
    funext o
    cases o with
    | none => rfl
    | some t => simp [hy]

def shadow_index_map {σ : Type} (ν : Type) (S : RationalShadowApproximation σ) : S.U ⊕ S.T → shadow_variable_support ν S :=
  Sum.elim (fun u => ⟨.inl u, Finset.inl_mem_disjSum.2 u.2⟩)
    fun t => ⟨.inr (.inl t), Finset.inr_mem_disjSum.2 (Finset.mem_map_of_mem _ t.2)⟩

theorem shadow_index_map_bijective {σ : Type} (ν : Type) (S : RationalShadowApproximation σ) : Function.Bijective (shadow_index_map ν S) := by
  constructor
  · refine Function.Injective.of_comp (f := Subtype.val) ?_
    have com_102 : Subtype.val ∘ shadow_index_map ν S = Sum.map Subtype.val (Sum.inl ∘ Subtype.val) := by
      funext p
      rcases p with p | p <;> rfl
    rw [com_102]
    exact Sum.map_injective.2 ⟨Subtype.val_injective, Sum.inl_injective.comp Subtype.val_injective⟩
  · rintro ⟨x, hx⟩
    rcases Finset.mem_disjSum.1 hx with ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
    · exact ⟨.inl ⟨a, ha⟩, rfl⟩
    · obtain ⟨t, ht, rfl⟩ := Finset.mem_map.1 hb
      exact ⟨.inr ⟨t, ht⟩, rfl⟩

theorem bounded_shadow_substitution {g : ℕ} {σ ν : Type} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {S : RationalShadowApproximation σ}
    (hρ : ∀ i, Bounded_1 g (ρ i)) (hS : S.Pol_100 g) (i : S.γ ⊕ (σ ⊕ ν)) : Bounded_1 g (shadow_polynomial_substitution ρ S i) := by
  rcases i with j | i | k
  · exact bounded_rename_of_le Sum.inl_injective (hS.2.1 j)
  · refine bounded_rename_of_le ?_ (hS.2.2 i)
    rintro (a | a) (b | b) h <;> simp_all
  · exact bounded_rename_of_le Sum.inr_injective (hρ k)

end PolynomialSupport_3

open PolynomialSupport_3 in
theorem multivariate_polynomial_condition_77 : polynomial_family_condition_47 := by
  intro G hG g σ ν K _ _ _ _ _ _ ρ S w hcard hρ hS h_loc_23993 h_loc_4279
  refine ⟨fun j => ?_, fun l => ?_⟩
  · exact hG (2 * g) S.γ K S.U S.H (w ∘ .inl) (by have := hS.1; omega)
      (fun j _ => effective_form_bound_mono (by omega) (hS.2.1 j)) h_loc_4279 j
  · have hsize := hG (2 * g) (S.γ ⊕ (σ ⊕ ν)) K (shadow_variable_support ν S) (shadow_polynomial_substitution ρ S) w
      (by rw [Fintype.card_sum]; have := hS.1; omega)
      (fun i _ => effective_form_bound_mono (by omega) (bounded_shadow_substitution hρ hS i)) h_loc_23993 l
    refine alg_of_size_reindex (Equiv.ofBijective _ (shadow_index_map_bijective ν S)) ?_ hsize
    rintro (p | p) <;> rfl

end w_arith.Variants_1.residue_model_polynomial_vector_condition.Field.FieldWithFinitelyGeneratedSubfield
