module
public import P.FiniteDerivationApply_M70480
public import P.ExistsScalarPreimage_M18346
public import P.MajorantIterateMono_M37856
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
namespace archimedean_bound_of_growth_duality
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : Alg_102 g y a) : Alg_102 g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_173 ?_, h_loc_24104.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end archimedean_bound_of_growth_duality

open MvPolynomial w_arith.V.EffectiveForm_1 archimedean_bound_of_growth_duality in
theorem number_field_absolute_value_condition_11 : archimedean_bound_of_growth_duality := by
  intro h_ne_zero_828 G G' hG hT h_loc_23519 g k _ _ θ r ι _ ρ hρ ω GradedFractionGenerators hS hC hD K _ _ _ o ξ hξ
  obtain ⟨Φ₀⟩ := h_ne_zero_828 k r ι ρ hρ ω GradedFractionGenerators hS hC K o ξ hξ
  obtain ⟨Φ, a, ha⟩ := exists_separating_coordinate_frame Φ₀
  obtain ⟨m, T, hgm, h_le_6811, hle_123, log_height_le_of_size_bound⟩ := homogeneous_coefficient_system_bound hG h_loc_23519 hρ hD hξ
  have hmono : ∀ i ≤ 50, G^[i] m ≤ G' g := fun i hi => (maj_100 hG hi m).trans h_le_6811
  have h_le_7478 : g ≤ G' g := hgm.trans ((prime_power_window_bounds_1 hG m).trans (hmono 1 (by omega)))
  haveI : IsEmpty (∅ : Finset Unit) := ⟨fun x => Finset.notMem_empty _ x.2⟩
  let e : ((∅ : Finset Unit) ⊕ T) ≃ T := Equiv.emptySum _ _
  have hme_109 : combine_selected_coordinates (fun _ : Unit => θ) ∅ ξ T = (fun t : T => ξ t) ∘ e := by
    funext x
    rcases x with x | x
    · exact isEmptyElim x
    · rfl
  refine ⟨Φ, T, ?_, ?_, ?_, ⟨a, ha⟩, ?_, ?_, fun l => ⟨?_, fun i => ?_⟩⟩
  · show IntermediateField.adjoin ℚ (Set.range fun _ : Unit => θ) = ⊤
    rw [Set.range_const]
    exact hD.1
  · have h_loc_21209 := hD.2.2.2.1
    have hgg := hD.2.2.2.2.2.1
    have h1 := twice_succ_le_prime_power_window hG m
    have h2 : G m ≤ G' g := by simpa using hmono 1 (by omega)
    simp only [Fintype.card_unit]
    omega
  · intro a' b l
    obtain ⟨q, hq, hqp⟩ := hD.2.2.2.2.2.2.2 a' b l
    let f : Option (Fin (r + 1)) → Unit ⊕ Fin (r + 1) := fun x => x.elim (Sum.inl ()) Sum.inr
    refine ⟨rename f q, Bounded_1.mono h_le_7478 (Bounded_1.rename f hq), ?_⟩
    rw [← hqp, aeval_rename]
    unfold GeneratedCotangent_1.specialise_1
    refine congrArg (fun v => aeval v q) ?_
    funext x
    cases x <;> rfl
  · rw [hme_109]
    exact hle_123.1.comp e e.injective
  · intro j
    obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hD.2.1
    refine ⟨rename (fun _ => none) μ, fun h0 => hμ0 ?_, (h_loc_15469.rename _).mono h_le_7478, ?_⟩
    · exact rename_injective _ (fun _ _ _ => rfl) (h0.trans (map_zero _).symm)
    · rw [aeval_rename]
      exact h_arg_11062
  · rw [hme_109]
    exact alg_of_size_comp_equiv e ((log_height_le_of_size_bound l).mono (by simpa using hmono 0 (by omega)))
  · rw [hme_109]
    exact alg_of_size_comp_equiv e ((specialization_of_effective_coset hG hT.1 hD Φ ha hle_123 hgm log_height_le_of_size_bound i l).mono (hmono 10 (by omega)))

end Corollaries_1.LogCotangent_1
