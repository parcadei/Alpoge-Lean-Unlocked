module
public import P.MatrixBoundsOfEntrywiseApprox_M48802

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open Neron_1 _root_.w_arith.AbelianHeights_1.Dual intermediate_field_valuation_condition_39 NumberField IsDedekindDomain Module Polynomial IntermediateField
open scoped NNReal ENNReal

namespace DedekindExtension

theorem valuation_bound_of_coordinate_bounds {K N : Type} [Field K] [Field N] [Algebra K N] [Algebra N ℂ] [Algebra K ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (D : Derivation K ℂ ℂ) {β : ℝ≥0} {g : ℕ} (t : Fin g → N)
    (y : N) (a : Fin g → N) (ha : ∀ i, w (algebraMap N ℂ (a i)) ≤ 1)
    (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β)
    (hD : KaehlerDifferential.D K N y = ∑ i, a i • KaehlerDifferential.D K N (t i)) :
    w (D (algebraMap N ℂ y)) ≤ β := by
  have key := congrArg (D.compAlgebraMap N).liftKaehlerDifferential hD
  simp only [Derivation.liftKaehlerDifferential_comp_D, map_sum, map_smul,
    Derivation.compAlgebraMap_apply] at key
  rw [key]
  refine Valuation.map_sum_le _ fun i _ => ?_
  rw [Algebra.smul_def, map_mul, ← one_mul β]
  exact mul_le_mul' (ha i) (hβ i)

theorem finite_dimensional_of_contains_base_extension {K E N : Type} [Field K] [Field E] [Field N] [Algebra K N] [Algebra E N]
    [FiniteDimensional E N] (F : IntermediateField K N) (h : ∀ z, algebraMap E N z ∈ F) : FiniteDimensional F N := by
  let : Algebra E F := ((algebraMap E N).codRestrict F h).toAlgebra
  have : IsScalarTower E F N := .of_algebraMap_eq fun _ => rfl
  exact Module.Finite.of_restrictScalars_finite E F N

theorem exists_common_number_field {E N : Type} [Field E] [Field N] [Algebra E N] [Algebra N ℂ] [Algebra E ℂ]
    [IsScalarTower E N ℂ] (w : Valuation ℂ ℝ≥0) (x : N) (q : ℂ[X])
    (hq : ∀ i, q.coeff i ∈ Set.range (algebraMap E ℂ) ∧ w (q.coeff i) ≤ 1)
    (h₀ : w (q.eval (algebraMap N ℂ x)) < 1) (h₁ : w (q.derivative.eval (algebraMap N ℂ x)) = 1) :
    ∃ p : E[X], (∀ i, w (algebraMap N ℂ (algebraMap E N (p.coeff i))) ≤ 1) ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).eval x)) < 1 ∧
      w (algebraMap N ℂ ((p.map (algebraMap E N)).derivative.eval x)) = 1 := by
  obtain ⟨p, rfl⟩ : ∃ p : E[X], p.map (algebraMap E ℂ) = q := (lifts_iff_coeff_lifts q).2 fun i => (hq i).1
  have ev : ∀ r : E[X], algebraMap N ℂ ((r.map (algebraMap E N)).eval x) = (r.map (algebraMap E ℂ)).eval
      (algebraMap N ℂ x) := fun r => by
    rw [eval_map_algebraMap, eval_map_algebraMap, aeval_algebraMap_apply]
  refine ⟨p, fun i => ?_, by rwa [ev], by rwa [derivative_map, ev, ← derivative_map]⟩
  have := (hq i).2
  rwa [coeff_map, IsScalarTower.algebraMap_apply E N ℂ] at this

theorem valuation_subring_lt_one_iff {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x < 1 ↔ v x < 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).lt_iff_lt (x := x) (y := 1)).symm

theorem reduced_evaluation_eq_one_iff {N : Type} [Field N] (v : Valuation N ℝ≥0) (x : N) :
    v.valuationSubring.valuation x = 1 ↔ v x = 1 := by
  simpa using ((Valuation.isEquiv_valuation_valuationSubring v).eq_iff (r := x) (s := 1)).symm

variable [Algebra base_field ℂ] {K : Ground_1} {J : Type} {s : AbsoluteValueExtensionPoint} {w : Valuation ℂ ℝ≥0} {T : J → ℂ}

theorem eval_mem_complexity_filtration (hG : is_gauss_valuation_on_family s w T) (P : MvPolynomial J K) : w (MvPolynomial.aeval T P) =
    (P.map (algebraMap K base_field)).support.sup fun d => s.v ((P.map (algebraMap K base_field)).coeff d) := by
  rw [← hG, MvPolynomial.aeval_map_algebraMap]

theorem valuation_aeval_le_one_iff (hG : is_gauss_valuation_on_family s w T) (P : MvPolynomial J K) :
    w (MvPolynomial.aeval T P) ≤ 1 ↔ ∀ d, s.v (algebraMap K base_field (P.coeff d)) ≤ 1 := by
  rw [eval_mem_complexity_filtration hG, Finset.sup_le_iff]
  refine ⟨fun h d => ?_, fun h d _ => ?_⟩
  · by_cases hd : d ∈ (P.map (algebraMap K base_field)).support
    · simpa [MvPolynomial.coeff_map] using h d hd
    · rw [MvPolynomial.notMem_support_iff, MvPolynomial.coeff_map] at hd
      simp [hd]
  · rw [MvPolynomial.coeff_map]
    exact h d

theorem exists_substitution_difference (hG : is_gauss_valuation_on_family s w T) (P : MvPolynomial J K) :
    ∃ c : K, w (MvPolynomial.aeval T P) = s.v (algebraMap K base_field c) := by
  rw [eval_mem_complexity_filtration hG]
  rcases (P.map (algebraMap K base_field)).support.eq_empty_or_nonempty with h | h
  · exact ⟨0, by simp [h]⟩
  · obtain ⟨d, -, hd⟩ := Finset.exists_mem_eq_sup _ h fun d => s.v ((P.map (algebraMap K base_field)).coeff d)
    exact ⟨P.coeff d, by rw [hd, MvPolynomial.coeff_map]⟩

theorem exists_base_value_of_mem_adjoin_1 (hG : is_gauss_valuation_on_family s w T) {z : ℂ} (hz : z ∈ adjoin K (Set.range T)) :
    ∃ c : K, w z = s.v (algebraMap K base_field c) := by
  obtain ⟨r, q, rfl⟩ := (mem_adjoin_range_iff (F := K) (i := T) (x := z)).1 hz
  obtain ⟨c₁, h₁⟩ := exists_substitution_difference hG r
  obtain ⟨c₂, h₂⟩ := exists_substitution_difference hG q
  exact ⟨c₁ / c₂, by rw [map_div₀, h₁, h₂, map_div₀, map_div₀]⟩

theorem valuation_aeval_reindex_le_one_iff (hG : is_gauss_valuation_on_family s w T) {g : ℕ} (e : J ≃ Fin g) (P : MvPolynomial (Fin g) K) :
    w (MvPolynomial.aeval (T ∘ e.symm) P) ≤ 1 ↔ ∀ d, s.v (algebraMap K base_field (P.coeff d)) ≤ 1 := by
  rw [← MvPolynomial.aeval_rename, valuation_aeval_le_one_iff hG]
  refine ⟨fun h d => ?_, fun h d => ?_⟩
  · simpa [MvPolynomial.coeff_rename_mapDomain _ e.symm.injective] using h (d.mapDomain e.symm)
  · have hd : d = (d.mapDomain e).mapDomain e.symm := by
      rw [← Finsupp.mapDomain_comp, e.symm_comp_self, Finsupp.mapDomain_id]
    rw [hd, MvPolynomial.coeff_rename_mapDomain _ e.symm.injective]
    exact h _


theorem algebraic_independence_base_change (hT : AlgebraicIndependent base_field T) {g : ℕ} (e : J ≃ Fin g) :
    AlgebraicIndependent K (T ∘ e.symm) :=
  (hT.comp _ e.symm.injective).restrictScalars (algebraMap K base_field).injective

theorem scalar_tower_intermediate_field {K : Ground_1} {E' : IntermediateField K ℂ} (N : IntermediateField E' ℂ) :
    IsScalarTower K N ℂ :=
  .of_algebraMap_eq fun _ => rfl

theorem valuation_subring_compatibility (k : WittHomogeneityHypotheses) {K : Ground_1} [NumberField K] {N : Type} [Field N] [Algebra K N] [Algebra N ℂ]
    [IsScalarTower K N ℂ] (w : Valuation ℂ ℝ≥0) (wK : HeightOneSpectrum (𝓞 K)) (O : ValuationSubring N)
    (hO : ∀ x, x ∈ O ↔ w (algebraMap N ℂ x) ≤ 1) {g : ℕ} (t : Fin g → N) (hind : AlgebraicIndependent K t)
    (hfin : FiniteDimensional (adjoin K (Set.range t)) N) (h_loc_17349 : valuation_extension_data_1 wK t O)
    (com_102 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c))
    (hres : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ adjoin K (Set.range t)) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1)
    (D : Derivation base_field ℂ ℂ) {β : ℝ≥0} (hβ : ∀ i, w (D (algebraMap N ℂ (t i))) ≤ β) (y : N)
    (hy : w (algebraMap N ℂ y) ≤ 1) : w (D (algebraMap N ℂ y)) ≤ β := by
  obtain ⟨O', h_loc_12522, h_loc_84⟩ := k.smooth_local_coordinates_exist K N g wK O t hind hfin h_loc_17349 com_102 hres
  have mem : ∀ x, x ∈ O' ↔ w (algebraMap N ℂ x) ≤ 1 := fun x => by
    rw [← SetLike.mem_coe, h_loc_12522, SetLike.mem_coe, hO]
  obtain ⟨a, ha, hD⟩ := h_loc_84.span y ((mem y).2 hy)
  exact valuation_bound_of_coordinate_bounds w (D.restrictScalars K) t y a (fun i => (mem _).1 (ha i)) hβ hD

end DedekindExtension

open DedekindExtension in
theorem dedekind_condition_of_witt_homogeneity : WittHomogeneityHypotheses → number_field_ideal_principle → matrix_bound_dedekind_ideal_condition := by
  intro k gp _ K _ J _ s w T E M hG hE h_le_7173 hM D β hβ y h_mem_436 hy
  subst hE
  have h_loc_7162 := (gp s J).2 w T hG
  obtain ⟨g, ⟨e⟩⟩ : ∃ g, Nonempty (J ≃ Fin g) := ⟨Nat.card J, ⟨Finite.equivFin J⟩⟩
  let E' : IntermediateField K ℂ := adjoin K (Set.range T)
  have h_loc_18099 : IsIntegral E' y := (hM y h_mem_436).1.isIntegral
  let N : IntermediateField E' ℂ := E'⟮y⟯
  have : FiniteDimensional E' N := adjoin.finiteDimensional h_loc_18099
  have := scalar_tower_intermediate_field N
  let f : N →ₐ[K] ℂ := IsScalarTower.toAlgHom K N ℂ
  obtain ⟨wK, hwK⟩ := (k.dual_extends_number_field_embedding K (algebraMap K base_field)).2.1 s
  let h_loc_1349 : Fin g → N := fun i => algebraMap E' N ⟨T (e.symm i), subset_adjoin K _ ⟨_, rfl⟩⟩
  have h_le_5949 : ∀ i, algebraMap N ℂ (h_loc_1349 i) = T (e.symm i) := fun i => by
    rw [← IsScalarTower.algebraMap_apply]
    rfl
  have h_loc_21738 : (fun i => f (h_loc_1349 i)) = T ∘ e.symm := funext h_le_5949
  let F : IntermediateField K N := adjoin K (Set.range h_loc_1349)
  have definable_valuation_condition : ∀ z : E', algebraMap E' N z ∈ F := by
    intro z
    have hle : E' ≤ F.map f := by
      refine adjoin_le_iff.2 ?_
      rintro _ ⟨j, rfl⟩
      exact ⟨h_loc_1349 (e j), subset_adjoin K _ ⟨e j, rfl⟩, congrArg T (e.symm_apply_apply j)⟩
    obtain ⟨u, hu, h_loc_19454⟩ := hle z.2
    have : u = algebraMap E' N z := Subtype.ext h_loc_19454
    exact this ▸ hu
  have hfin : FiniteDimensional F N := finite_dimensional_of_contains_base_extension F definable_valuation_condition
  let v : Valuation N ℝ≥0 := w.comap (algebraMap N ℂ)
  let O := v.valuationSubring
  have hO : v.IsEquiv O.valuation := Valuation.isEquiv_valuation_valuationSubring v
  have finite_pair_index_1 : ∀ x : N, (x : ℂ) ∈ M := by
    let M' : IntermediateField E' ℂ := { M with algebraMap_mem' := fun z => h_le_7173 z.2 }
    have hNM : N ≤ M' := adjoin_simple_le_iff.2 h_mem_436
    exact fun x => hNM x.2
  have valuation_eq_one_1 : ∀ x : N, ∃ c : K, O.valuation x = O.valuation (algebraMap K N c) := by
    intro x
    obtain ⟨z, hz, hxz⟩ := (hM _ (finite_pair_index_1 x)).2.1
    obtain ⟨c, hc⟩ := exists_base_value_of_mem_adjoin_1 hG hz
    refine ⟨c, hO.eq_iff.1 ?_⟩
    change w (x : ℂ) = w (algebraMap K ℂ c)
    rw [hxz, hc, ← h_loc_7162.2.1]
    rfl
  have modular_coordinate_additive_map : ∀ x ∈ O, ∃ q : N[X], (∀ i, q.coeff i ∈ O ∧ q.coeff i ∈ F) ∧
      O.valuation (q.eval x) < 1 ∧ O.valuation (q.derivative.eval x) = 1 := by
    intro x hx
    obtain ⟨q, hq, hq₀, hq₁⟩ := (hM _ (finite_pair_index_1 x)).2.2 ((Valuation.mem_valuationSubring_iff v x).1 hx)
    obtain ⟨p, hp, hp₀, hp₁⟩ := exists_common_number_field (E := E') w x q (fun i => ⟨⟨⟨_, (hq i).1⟩, rfl⟩, (hq i).2⟩) hq₀ hq₁
    refine ⟨p.map (algebraMap E' N), fun i => ⟨?_, ?_⟩, ?_, ?_⟩
    · rw [coeff_map]
      exact (Valuation.mem_valuationSubring_iff v _).2 (hp i)
    · rw [coeff_map]
      exact definable_valuation_condition _
    · exact (valuation_subring_lt_one_iff v _).2 hp₀
    · exact (reduced_evaluation_eq_one_iff v _).2 hp₁
  have h_loc_14274 : valuation_extension_data_1 wK h_loc_1349 O := by
    intro P
    rw [Valuation.mem_valuationSubring_iff]
    change w (f (MvPolynomial.aeval h_loc_1349 P)) ≤ 1 ↔ _
    rw [MvPolynomial.comp_aeval_apply, h_loc_21738, valuation_aeval_reindex_le_one_iff hG e]
    exact forall_congr' fun d => hwK _
  have hind : AlgebraicIndependent K h_loc_1349 := by
    have h_loc_20704 : ⇑f ∘ h_loc_1349 = T ∘ e.symm := h_loc_21738
    exact AlgebraicIndependent.of_comp f (h_loc_20704 ▸ algebraic_independence_base_change h_loc_7162.1 e)
  have h_le_2894 : algebraMap N ℂ ⟨y, mem_adjoin_simple_self E' y⟩ = y := rfl
  have := valuation_subring_compatibility k w wK O (fun x => Valuation.mem_valuationSubring_iff v x) h_loc_1349 hind hfin h_loc_14274 valuation_eq_one_1 modular_coordinate_additive_map D
    (fun i => (h_le_5949 i).symm ▸ hβ (e.symm i)) ⟨y, mem_adjoin_simple_self E' y⟩ (h_le_2894.symm ▸ hy)
  rwa [h_le_2894] at this

end w_arith.AbelianHeights_1.RelativeForm_1
