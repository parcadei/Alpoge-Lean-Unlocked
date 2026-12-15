module
public import P.GrowthDualityHypotheses_M48503
public import P.OneMatrixAction_M60378
public import P.AevalSpecialise_M69208
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
open MvPolynomial w_arith.V.EffectiveForm_1

private theorem exists_scalar_preimage {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) : ∃ e, algebraMap E Ω e = c := by
  have int_109 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (int_109.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

private theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : Alg_102 g y a) : Alg_102 g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_173 ?_, h_loc_24104.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

theorem sized_polynomial_coordinate_bound {G G' : ℕ → ℕ} (hG : Num_100 G) (h_loc_23519 : growth_duality_valuation_comparison G G') (S : SmoothHomogeneousPresentation) {g : ℕ} {θ : S.k}
    (hS : S.homogeneous_chart_data g θ) {ι' : Type} {σ : ι' → MvPolynomial (Fin (S.r + 1)) S.k} (h_ne_zero_788 : ∀ i, Sized_1 g θ (σ i))
    {o : Fin (S.r + 1)} {x : Fin (S.r + 1) → S.E} (hx : S.ω.projective_chart_condition_1 o x) (h_loc_17434 : ∀ i, aeval x (σ i) = 0) {g₀ : ℕ}
    (hg₀ : g ≤ g₀) :
    ∃ (m : ℕ) (Ω : Type) (_ : Field Ω) (_ : IsAlgClosed Ω) (_ : Algebra S.k Ω) (_ : Algebra S.E Ω)
      (_ : IsScalarTower S.k S.E Ω) (ξ : Fin (S.r + 1) → Ω) (T : Finset (Fin (S.r + 1))),
      g₀ ≤ m ∧ G^[50] m ≤ G' g₀ ∧ S.ω.projective_chart_condition_1 o ξ ∧ (∀ i, aeval ξ (σ i) = 0) ∧
      IsTranscendenceBasis S.E (fun t : T => ξ t) ∧ (∀ l, Alg_102 m (fun t : T => ξ t) (ξ l)) ∧
      is_specialization_over S.E ξ x ∧ ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[50] m) h →
        aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval (fun i => i.elim (algebraMap S.k S.E θ) x) h ≠ 0 := by
  classical
  obtain ⟨_, hD, -⟩ := hS
  have h_loc_2363 : ∀ i, Sized_1 g θ (S.ρ i) := hD.2.2.2.2.2.2.1
  have h_loc_21209 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hD.2.1
  have local_valuation_transfer_of_variable_family : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  let indexed_univariate_polynomial : Option (Fin (S.r + 1)) → S.E := fun i => i.elim (algebraMap S.k S.E θ) x
  obtain ⟨m, Ω, instF, instC, h_loc_12112, W, T, hgm, h_le_6811, hspec, hbasis, hsize, h_loc_3318⟩ :=
    h_loc_23519 g₀ (Option (Fin (S.r + 1))) S.E indexed_univariate_polynomial (by simp; omega)
  letI h_loc_6061 : Algebra S.k Ω := ((algebraMap S.E Ω).comp (algebraMap S.k S.E)).toAlgebra
  haveI instT : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 49 (G m))
  have h_mem_816 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[50] m) h → aeval indexed_univariate_polynomial h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun eva_108 => h_loc_3318 h hh eva_108 hx
  have h_le_7478 : g ≤ G^[50] m := (hg₀.trans hgm).trans (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 50 m)
  have h_loc_7050 : W none = algebraMap S.k Ω θ := by
    have h_loc_7493 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_mem_816 (rename (fun _ => none) μ) ((h_loc_15469.rename _).mono h_le_7478) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k S.E).toIntAlgHom μ
        rw [h_arg_11062, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := exists_scalar_preimage (E := S.E) hμ0 h_loc_7493
    have hx0 := hspec (X none - C e) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he, ← hx0]
    exact (IsScalarTower.algebraMap_apply S.k S.E Ω θ).symm
  let ξ : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_loc_15393 : (fun i : Option (Fin (S.r + 1)) => i.elim (algebraMap S.k Ω θ) ξ) = W := by
    funext i
    rcases i with _ | l
    · exact h_loc_7050.symm
    · rfl
  have h_loc_17504 : ∀ p : MvPolynomial (Fin (S.r + 1)) S.k, Sized_1 g θ p → aeval x p = 0 → aeval ξ p = 0 := by
    intro p ⟨q, hq, hqp⟩ hp
    have hx0 : aeval indexed_univariate_polynomial q = 0 := by
      rw [GeneratedCotangent_1.aeval_specialize_none θ q indexed_univariate_polynomial rfl, hqp]
      exact hp
    have h := h_mem_816 q (hq.mono h_le_7478) hx0
    rwa [GeneratedCotangent_1.aeval_specialize_none θ q W h_loc_7050, hqp] at h
  have h_loc_23709 : ξ o = 1 := by
    have h := h_mem_816 (X (some o) - 1) (((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hx.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic S.E (W none)
    rw [h_loc_7050, IsScalarTower.algebraMap_apply S.k S.E Ω]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have h_loc_9972 : IsTranscendenceBasis S.E fun t : T₀ => ξ t := by
    refine ⟨hbasis.1.comp e e.injective, fun s hs hsub => ?_⟩
    have hr : Set.range (fun t : T₀ => ξ t) = Set.range fun t : T => W t :=
      EquivLike.range_comp (fun t : T => W t) e
    rw [hr] at hsub ⊢
    exact hbasis.2 s hs hsub
  have h_loc_84 : S.ω.projective_chart_condition_1 o ξ := ⟨hx.1, h_loc_23709, fun i => h_loc_17504 _ (h_loc_2363 i) (hx.2.2 i)⟩
  have h_loc_19902 : ∀ i, aeval ξ (σ i) = 0 := fun i => h_loc_17504 _ (h_ne_zero_788 i) (h_loc_17434 i)
  have hcomp : (fun t : T₀ => ξ t) = (fun t : T => W t) ∘ e := funext fun t => rfl
  have log_height_le_of_size_bound : ∀ l, Alg_102 m (fun t : T₀ => ξ t) (ξ l) := by
    intro l
    rw [hcomp]
    exact alg_of_size_comp_equiv e (hsize (some l))
  have commuting_matrix_polynomial_relation : is_specialization_over S.E ξ x := by
    intro q hq
    have h := hspec (rename some q) (by rw [aeval_rename]; exact hq)
    rwa [aeval_rename] at h
  have h_loc_10343 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[50] m) h →
      aeval (fun i => i.elim (algebraMap S.k Ω θ) ξ) h ≠ 0 → aeval indexed_univariate_polynomial h ≠ 0 := by
    intro h hb eva_108
    rw [h_loc_15393] at eva_108
    exact h_loc_3318 h hb eva_108
  exact ⟨m, Ω, instF, instC, h_loc_6061, h_loc_12112, instT, ξ, T₀, hgm, h_le_6811, h_loc_84, h_loc_19902, h_loc_9972, log_height_le_of_size_bound, commuting_matrix_polynomial_relation, h_loc_10343⟩

end Corollaries_1.LogCotangent_1.growth_duality_local_valuation_bound
