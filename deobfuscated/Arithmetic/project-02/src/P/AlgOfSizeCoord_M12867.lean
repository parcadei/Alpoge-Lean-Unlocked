module
public import P.UltrafilterBoxFamily_M11172
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.smooth_presentation_comparison
open MvPolynomial w_arith.V.EffectiveForm_1

theorem aeval_int_comp_ring_hom {σ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) (w : σ → A)
    (H : MvPolynomial σ ℤ) : aeval (fun i => φ (w i)) H = φ (aeval w H) := by
  simp only [aeval_def]
  rw [eval₂_comp_left]
  congr 1
  exact RingHom.ext_int _ _

theorem alg_of_size_of_map_1 {τ A B : Type} [CommRing A] [CommRing B] {φ : A →+* B}
    (hφ : Function.Injective φ) {y : τ → A} {x : A} {g : ℕ} (h : Alg_102 g (fun t => φ (y t)) (φ x)) :
    Alg_102 g y x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨H, h_ne_zero_173, h_loc_24104, hφ ?_⟩
  rw [map_zero, ← aeval_int_comp_ring_hom, ← hH]
  refine congrArg (fun v => aeval v H) (funext fun o => ?_)
  cases o <;> rfl

theorem algebraic_size_under_embedding {τ A B : Type} [CommRing A] [CommRing B] (φ : A →+* B) {x : A} {g : ℕ}
    (h : Exceptional_1 g fun _ : Unit => x) (y : τ → B) : Alg_102 g y (φ x) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (fun _ => none) H, fun h0 => h_ne_zero_173 (rename_injective _ (fun _ _ _ => rfl)
    (h0.trans (map_zero _).symm)), h_loc_24104.rename _, ?_⟩
  rw [aeval_rename]
  have h1 := aeval_int_comp_ring_hom φ (fun _ : Unit => x) H
  rw [hH, map_zero] at h1
  exact h1

theorem alg_106 {τ K : Type} [CommRing K] (y : τ → K) (i : τ) : Alg_102 2 y (y i) := by
  refine ⟨X none - X (some i), fun h => ?_, (degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (degree_coeff_bound_variable _), by simp⟩
  have h1 := congrArg (MvPolynomial.eval fun o : Option τ => if o = none then (1 : ℤ) else 0) h
  simp at h1

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : Alg_102 g y a) : Alg_102 g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_173 ?_, h_loc_24104.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem compositum_tower_compatibility {F L E ι : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
    (v : L →ₐ[F] E) (x : ι → L) (h : ∀ y, v y ∈ IntermediateField.adjoin F (Set.range fun i => v (x i))) :
    IntermediateField.adjoin F (Set.range x) = ⊤ := by
  rw [eq_top_iff]
  intro y _
  have hy : v y ∈ (IntermediateField.adjoin F (Set.range x)).map v := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    exact h y
  obtain ⟨z, hz, hzy⟩ := (IntermediateField.mem_map _).1 hy
  rwa [v.toRingHom.injective hzy] at hz

end Corollaries_1.LogCotangent_1.smooth_presentation_comparison
