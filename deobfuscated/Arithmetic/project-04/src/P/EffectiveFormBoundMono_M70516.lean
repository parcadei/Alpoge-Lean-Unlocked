module
public import P.RelationTermSubstitution_M51548

@[expose] public section

namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1

namespace alg_of_size_map

theorem bounded_rename_of_le {σ σ' : Type} {f : σ → σ'} (hf : Function.Injective f) {g : ℕ} {H : MvPolynomial σ ℤ}
    (hH : Bounded_1 g H) : Bounded_1 g (rename f H) := by
  classical
  refine ⟨(totalDegree_rename_le f H).trans hH.1, ?_⟩
  rw [support_rename_of_injective hf, Finset.sum_image fun a _ b _ h => Finsupp.mapDomain_injective hf h]
  simpa only [coeff_rename_mapDomain f hf] using hH.2

theorem effective_form_bound_mono {g g' : ℕ} {σ : Type} {H : MvPolynomial σ ℤ} (h : g ≤ g') (hH : Bounded_1 g H) :
    Bounded_1 g' H :=
  ⟨hH.1.trans h, hH.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

end alg_of_size_map

open alg_of_size_map in
theorem alg_of_size_map_2 : alg_of_size_map := by
  intro g g' τ τ' K K' _ _ φ e y y' x he hy hg hx
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_17913⟩ := hx
  refine ⟨rename (Option.map e) H, ?_, effective_form_bound_mono hg (bounded_rename_of_le (Option.map_injective he) h_loc_24104), ?_⟩
  · exact fun h => h_ne_zero_173 (rename_injective _ (Option.map_injective he) (h.trans (map_zero _).symm))
  · have h_loc_24996 : ((fun o : Option τ' => o.elim (φ x) y') ∘ Option.map e) = φ ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o with
      | none => rfl
      | some t => exact hy t
    rw [aeval_rename, h_loc_24996]
    have h := AlgHom.congr_fun (MvPolynomial.comp_aeval (R := ℤ) (fun o : Option τ => o.elim x y) φ.toIntAlgHom) H
    simp only [AlgHom.comp_apply, h_loc_17913, map_zero] at h
    exact h.symm

end w_arith.Variants_1.residue_model_polynomial_vector_condition.PolynomialFieldExtensions_2
