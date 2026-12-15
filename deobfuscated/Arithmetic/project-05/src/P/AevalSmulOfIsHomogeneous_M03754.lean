module
public import P.GrowthDualityHypotheses_M48503
public import P.IntegralRelationOfRelativelyClosed_M48423
public import P.AevalSpecialise_M69208
import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace full_locus_witness

variable {k : Type} [Field k] {r : ℕ} {ι : Type} {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ}

private theorem aeval_smul_of_is_homogeneous {R S σ : Type} [CommSemiring R] [CommSemiring S] [Algebra R S]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : S) (x : σ → S) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

private theorem homogeneous_aeval_eq_zero_iff {E L : Type} [Field E] [Field L] [Algebra k L] [Algebra E L] {P : ω.FieldValuedPoint L}
    {x : Fin (r + 1) → L} (h : P.BaseChangeCompatibility x) {q : MvPolynomial (Fin (r + 1)) E} {e : ℕ} (hq : q.IsHomogeneous e) :
    aeval P.1.rep q = 0 ↔ aeval x q = 0 := by
  obtain ⟨u, hu, hx⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep P)
  rw [hx, aeval_smul_of_is_homogeneous hq, mul_eq_zero, or_iff_right (pow_ne_zero _ hu)]

theorem exists_scalar_preimage {E Ω : Type} [Field E] [CharZero E] [IsAlgClosed E] [Field Ω] [Algebra E Ω]
    {μ : MvPolynomial Unit ℤ} (hμ : μ ≠ 0) {c : Ω} (hc : aeval (fun _ => c) μ = 0) :
    ∃ e, algebraMap E Ω e = c := by
  have int_109 : IsAlgebraic ℤ c := by
    by_contra h
    have hind : AlgebraicIndependent ℤ fun _ : Unit => c := algebraicIndependent_unique_type_iff.2 h
    exact hμ (hind (hc.trans (map_zero _).symm))
  have hint : IsIntegral E c := (int_109.extendScalars (algebraMap ℤ E).injective_int).isIntegral
  exact RingHom.mem_range.1 (minpoly.mem_range_of_degree_eq_one E c
    (IsAlgClosed.degree_eq_one_of_irreducible E (minpoly.irreducible hint)))

theorem alg_of_size_comp_equiv {τ τ' K : Type} [CommRing K] (e : τ ≃ τ') {y : τ' → K} {a : K} {g : ℕ}
    (h : Alg_102 g y a) : Alg_102 g (y ∘ e) a := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map e.symm) H, fun h0 => h_ne_zero_173 ?_, h_loc_24104.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.symm.injective) (h0.trans (map_zero _).symm)
  · rw [aeval_rename]
    refine (congrArg (fun v => aeval v H) ?_).trans hH
    funext o
    cases o <;> simp

end full_locus_witness

theorem number_field_valuation_test_holds : number_field_valuation_test_1 := by
  classical
  intro hC G G' hG h_loc_23519 S g θ hS K _ _ o ζ hgen
  obtain ⟨_, hD, -⟩ := hS
  have h_loc_21209 : S.r + 1 ≤ g := hD.2.2.2.1
  obtain ⟨μ, hμ0, h_loc_15469, h_arg_11062⟩ := hD.2.1
  have local_valuation_transfer_of_variable_family : ∀ b, b ≤ G b := fun b => le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (b + 2)) (hG.2 b))
  obtain ⟨K₀, _, _, _, _, Z, ⟨h_loc_18639, ξ, hξ, h_loc_16558, -⟩, h_loc_8499⟩ := S.exists_intermediate_field_model hC hgen
  haveI : CharZero K₀ := charZero_of_injective_algebraMap (algebraMap S.k K₀).injective
  haveI : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  haveI : IsAlgClosed S.E := IsAlgClosure.isAlgClosed S.k
  let x : Option (Fin (S.r + 1)) → K₀ := fun i => i.elim (algebraMap S.k K₀ θ) ξ
  obtain ⟨m, Ω, _, _, _, W, T, hgm, h_le_6811, hspec, hbasis, hsize, h_loc_3318⟩ :=
    h_loc_23519 g (Option (Fin (S.r + 1))) K₀ x (by simp; omega)
  letI : Algebra S.E Ω := ((algebraMap K₀ Ω).comp (algebraMap S.E K₀)).toAlgebra
  letI : Algebra S.k Ω := ((algebraMap K₀ Ω).comp (algebraMap S.k K₀)).toAlgebra
  haveI : IsScalarTower S.E K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k K₀ Ω := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower S.k S.E Ω := IsScalarTower.of_algebraMap_eq fun c => by
    change algebraMap K₀ Ω (algebraMap S.k K₀ c) = algebraMap K₀ Ω (algebraMap S.E K₀ (algebraMap S.k S.E c))
    exact congrArg (algebraMap K₀ Ω) (IsScalarTower.algebraMap_apply S.k S.E K₀ c)
  have h_le_6685 : m ≤ G' g := (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 50 m).trans h_le_6811
  have h2 : 2 ≤ G^[50] m :=
    le_trans (le_trans (by omega) (le_trans (Nat.le_self_pow (by omega) (m + 2)) (hG.2 m)))
      (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 49 (G m))
  have h_mem_816 : ∀ h : MvPolynomial (Option (Fin (S.r + 1))) ℤ, Bounded_1 (G^[50] m) h → aeval x h = 0 →
      aeval W h = 0 := fun h hh hx => by_contra fun eva_108 => h_loc_3318 h hh eva_108 hx
  have h_le_7478 : g ≤ G^[50] m := hgm.trans (Function.id_le_iterate_of_id_le local_valuation_transfer_of_variable_family 50 m)
  have h_loc_7050 : W none = algebraMap K₀ Ω (algebraMap S.k K₀ θ) := by
    have h_loc_7493 : aeval (fun _ : Unit => W none) μ = 0 := by
      have h := h_mem_816 (rename (fun _ => none) μ) ((h_loc_15469.rename _).mono h_le_7478) (by
        rw [aeval_rename]
        have h := comp_aeval_apply (f := fun _ : Unit => θ) (algebraMap S.k K₀).toIntAlgHom μ
        rw [h_arg_11062, map_zero] at h
        exact h.symm)
      rwa [aeval_rename] at h
    obtain ⟨e, he⟩ := full_locus_witness.exists_scalar_preimage (E := S.E) hμ0 h_loc_7493
    have hx0 := hspec (X none - C (algebraMap S.E K₀ e)) (by
      rw [map_sub, aeval_X, aeval_C, ← he]
      exact sub_self _)
    rw [map_sub, aeval_X, aeval_C, sub_eq_zero, Algebra.algebraMap_self, RingHom.id_apply] at hx0
    rw [← he]
    exact congrArg (algebraMap K₀ Ω) hx0.symm
  let ζ' : Fin (S.r + 1) → Ω := fun l => W (some l)
  have h_loc_17569 : ∀ i, aeval ζ' (S.ρ i) = 0 := by
    intro i
    obtain ⟨q, hq, h_lt_1147⟩ := hD.2.2.2.2.2.2.1 i
    have hx0 : aeval x q = 0 := by
      rw [GeneratedCotangent_1.aeval_specialize_none θ q x rfl, h_lt_1147]
      exact hξ.2.2 i
    have h := h_mem_816 q (hq.mono h_le_7478) hx0
    rwa [GeneratedCotangent_1.aeval_specialize_none θ q W h_loc_7050, h_lt_1147] at h
  have h_loc_7612 : ζ' h_loc_18639 = 1 := by
    have h := h_mem_816 (X (some h_loc_18639) - 1) (((degree_coeff_bound_variable _).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant 1)).mono h2) (by
      rw [map_sub, aeval_X, map_one]
      exact sub_eq_zero.2 hξ.2.1)
    rwa [map_sub, aeval_X, map_one, sub_eq_zero] at h
  obtain ⟨Z', hZ'⟩ :=
    HomogeneousCoefficientSystem.FieldValuedPoint.exists_point_of_homogeneous_zero S.homogeneous h_loc_17569 ⟨h_loc_18639, hξ.1, by rw [h_loc_7612]; exact one_ne_zero⟩
  have hnone : none ∉ T := by
    intro hT
    refine hbasis.1.transcendental ⟨none, hT⟩ ?_
    change IsAlgebraic K₀ (W none)
    rw [h_loc_7050]
    exact isAlgebraic_algebraMap _
  let T₀ : Finset (Fin (S.r + 1)) := Finset.univ.filter fun l => some l ∈ T
  let e : T₀ ≃ T := Equiv.ofBijective (fun t => ⟨some t.1, (Finset.mem_filter.1 t.2).2⟩) (by
    constructor
    · intro a b hab
      exact Subtype.ext (Option.some_injective _ (congrArg Subtype.val hab))
    · rintro ⟨_ | l, hl⟩
      · exact absurd hl hnone
      · exact ⟨⟨l, Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩⟩, rfl⟩)
  have hind : AlgebraicIndependent S.E fun t : T₀ => ζ' t :=
    (hbasis.1.comp e e.injective).restrictScalars (algebraMap S.E K₀).injective
  refine ⟨Ω, inferInstance, inferInstance, inferInstance, inferInstance, Z', h_loc_18639, ζ', T₀,
    ⟨⟨hξ.1, h_loc_7612, h_loc_17569⟩, hZ', hind, fun l => ?_⟩, ?_⟩
  · exact (full_locus_witness.alg_of_size_comp_equiv e (hsize (some l))).mono h_le_6685
  ·
    refine Set.eq_univ_of_forall fun p => ?_
    intro q d hq h0
    have h1 : aeval ζ' q = 0 := (full_locus_witness.homogeneous_aeval_eq_zero_iff hZ' hq).1 h0
    have h2 : aeval ξ q = 0 := by
      have h := hspec (rename some (map (algebraMap S.E K₀) q)) (by
        rw [aeval_rename, aeval_map_algebraMap]
        exact h1)
      rwa [aeval_rename, aeval_map_algebraMap] at h
    have hp : p ∈ S.binary_witt_polynomials Z := by rw [h_loc_8499]; trivial
    exact hp q d hq ((full_locus_witness.homogeneous_aeval_eq_zero_iff h_loc_16558 hq).2 h2)

end Corollaries_1.LogCotangent_1
