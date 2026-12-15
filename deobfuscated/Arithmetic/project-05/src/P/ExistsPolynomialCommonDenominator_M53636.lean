module
public import P.WittLiftSubtractionCompatibility_M59692

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.has_ramification_bound
open Polynomial

variable {κ : Type} [Field κ] {r n : ℕ} {law : Fin n → Fin (r + 1) → MvPolynomial (Fin (r + 1) ⊕ Fin (r + 1)) κ}
  {V : Type} [AddCommGroup V] (c : ProjectiveLawRepresentation law V) {q : ℕ} {π : Module.End ℤ V}

theorem frobenius_pow_coordinates (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (i : ℕ) {v : V}
    {x : Fin (r + 1) → κ} (h : c.Has v x) : c.Has ((π ^ i) v) fun l => x l ^ q ^ i := by
  induction i with
  | zero => simpa using h
  | succ i ih =>
    rw [pow_succ', Module.End.mul_apply]
    convert hπ _ _ ih using 1
    funext l
    rw [← pow_mul, pow_succ]

theorem finite_fixed_points_of_frobenius_iterate (hπ : ∀ v x, c.Has v x → c.Has (π v) fun l => x l ^ q) (hq : 2 ≤ q) {j : ℕ} (hj : j ≠ 0) :
    {v : V | (π ^ j) v = v}.Finite := by
  classical
  have hQ : 1 < q ^ j := Nat.one_lt_pow hj (by omega)
  have eva_108 : (X ^ (q ^ j) - X : κ[X]) ≠ 0 := by
    intro h
    have := congrArg (fun P => coeff P (q ^ j)) h
    simp only [coeff_sub, coeff_X_pow, if_pos rfl, coeff_X, coeff_zero] at this
    rw [if_neg (ne_of_lt hQ)] at this
    norm_num at this
  let T := (X ^ (q ^ j) - X : κ[X]).roots.toFinset
  refine (Set.finite_iUnion (fun y : Fin (r + 1) → T =>
    Set.Subsingleton.finite (s := {v : V | c.Has v fun l => (y l : κ)}) fun v wed_100 w hw => c.ext wed_100 hw)).subset ?_
  intro v wed_100
  obtain ⟨x, hx⟩ := c.exists_point_of_homogeneous_zero v
  obtain ⟨o, ho⟩ := Function.ne_iff.1 (c.ne_zero hx)
  have ho' : x o ≠ 0 := by simpa using ho
  have hx' : c.Has v ((x o)⁻¹ • x) := (c.base_change_iff_point_condition hx).2 ⟨(x o)⁻¹, inv_ne_zero ho', rfl⟩
  have hxo : ((x o)⁻¹ • x) o = 1 := by simp [ho']
  have h2 := frobenius_pow_coordinates c hπ j hx'
  rw [show (π ^ j) v = v from wed_100] at h2
  obtain ⟨c₀, -, hc₀⟩ := (c.base_change_iff_point_condition hx').1 h2
  have h1 : c₀ = 1 := by simpa [hxo] using (congrFun hc₀ o).symm
  have hmem : ∀ l, ((x o)⁻¹ • x) l ∈ T := by
    intro l
    rw [Multiset.mem_toFinset, mem_roots eva_108]
    have := congrFun hc₀ l
    simp only [h1, one_smul] at this
    simp only [IsRoot.def, eval_sub, eval_pow, eval_X, this, sub_self]
  exact Set.mem_iUnion.2 ⟨fun l => ⟨_, hmem l⟩, hx'⟩

theorem map_eq_zero_of_finite_range {W : Type} [AddCommGroup W] (φ : W →+ V) (height_ratio_le : add_subgroup_condition (⊤ : AddSubgroup W))
    (hfin : (Set.range φ).Finite) (w : W) : φ w = 0 := by
  haveI : Finite φ.range := Set.Finite.to_subtype (by rw [AddMonoidHom.coe_range]; exact hfin)
  obtain ⟨w', -, hw'⟩ := height_ratio_le (Nat.card φ.range) Nat.card_pos.ne' w (AddSubgroup.mem_top w)
  have := card_nsmul_eq_zero' (G := φ.range) (x := ⟨φ w', w', rfl⟩)
  rw [← hw', map_nsmul]
  simpa using congrArg Subtype.val this

theorem exists_polynomial_common_denominator (p : ℚ[X]) :
    ∃ (P : ℤ[X]) (k : ℤ), k ≠ 0 ∧ P.map (algebraMap ℤ ℚ) = C (algebraMap ℤ ℚ k) * p := by
  obtain ⟨b, hb, h⟩ := IsLocalization.integerNormalization_spec (nonZeroDivisors ℤ) p
  refine ⟨IsLocalization.integerNormalization (nonZeroDivisors ℤ) p, b, nonZeroDivisors.ne_zero hb, ?_⟩
  rw [h, ← smul_eq_C_mul, algebraMap_smul]

end Corollaries_1.LogCotangent_1.has_ramification_bound

namespace Corollaries_1.LogCotangent_1
open Polynomial has_ramification_bound

theorem ramification_bound_2 : has_ramification_bound := by
  intro h_loc_6093 κ _ _ r n law V _ c q π hq hπ W _ s f hf height_ratio_le h_loc_13670 hfin
  classical
  have hex : ∃ k, ∃ F : ℤ[X], F ≠ 0 ∧ F.natDegree = k ∧ ∀ w, aeval π F (f w) = 0 := by
    obtain ⟨F, hF, h_loc_4252⟩ := h_loc_6093 κ r n law V c q π hq hπ W s f hf height_ratio_le h_loc_13670 hfin
    exact ⟨_, F, hF, rfl, h_loc_4252⟩
  obtain ⟨F, hF0, h_diff_80, h_loc_4252⟩ := Nat.find_spec hex
  have stable_subspace_of_commuting_span : ∀ G : ℤ[X], G ≠ 0 → (∀ w, aeval π G (f w) = 0) → F.natDegree ≤ G.natDegree := by
    intro G hG h_loc_2234
    rw [h_diff_80]
    exact Nat.find_min' hex ⟨G, hG, rfl, h_loc_2234⟩
  refine ⟨F, fun j hj => ?_, h_loc_4252⟩
  have h_inj_67 : Function.Injective (algebraMap ℤ ℚ) := (algebraMap ℤ ℚ).injective_int
  have hinj : Function.Injective (Polynomial.map (algebraMap ℤ ℚ)) := map_injective _ h_inj_67
  by_cases hcop : IsCoprime (F.map (algebraMap ℤ ℚ)) ((X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ))
  · obtain ⟨a', b', hab⟩ := hcop
    obtain ⟨a, mem_level_three_of_related, hka, ha⟩ := exists_polynomial_common_denominator a'
    obtain ⟨b, analytic_growth_bound_of_local_estimates, residue_matrix_finset_property, hb⟩ := exists_polynomial_common_denominator b'
    refine ⟨C analytic_growth_bound_of_local_estimates * a, C mem_level_three_of_related * b, mem_level_three_of_related * analytic_growth_bound_of_local_estimates, mul_ne_zero hka residue_matrix_finset_property, hinj ?_⟩
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_C, ha, hb, map_mul, C_mul]
    linear_combination (C (algebraMap ℤ ℚ mem_level_three_of_related) * C (algebraMap ℤ ℚ analytic_growth_bound_of_local_estimates)) * hab
  · exfalso
    have hF' : F.map (algebraMap ℤ ℚ) ≠ 0 := fun h => hF0 (hinj (by rw [h, Polynomial.map_zero]))
    obtain ⟨z, hzu, h_loc_8439, ⟨F₁', h_arg_3506⟩, ⟨h', hh'⟩⟩ : ∃ z : ℚ[X], z ∈ nonunits ℚ[X] ∧ z ≠ 0 ∧
        z ∣ F.map (algebraMap ℤ ℚ) ∧ z ∣ (X ^ j - 1 : ℤ[X]).map (algebraMap ℤ ℚ) := by
      by_contra! H
      exact hcop (EuclideanDomain.isCoprime_of_dvd (fun h => hF' h.1) fun z hz h_loc_8439 h_loc_4881 => H z hz h_loc_8439 h_loc_4881)
    have h_ne_zero_512 : F₁' ≠ 0 := by rintro rfl; exact hF' (by rw [h_arg_3506, mul_zero])
    have h_lt_877 : 0 < z.natDegree := by
      rw [Nat.pos_iff_ne_zero]
      intro h0
      obtain ⟨x, rfl⟩ := natDegree_eq_zero.1 h0
      exact hzu (isUnit_C.2 (isUnit_iff_ne_zero.2 fun hx => h_loc_8439 (by rw [hx, C_0])))
    obtain ⟨F₁, k₁, hk₁, hF₁⟩ := exists_polynomial_common_denominator F₁'
    obtain ⟨H, linear_approximation_filter, h_loc_10353, hH⟩ := exists_polynomial_common_denominator h'
    have hrel : C linear_approximation_filter * ((X ^ j - 1) * F₁) = C k₁ * (H * F) := by
      apply hinj
      simp only [Polynomial.map_mul, Polynomial.map_C, hF₁, hH]
      rw [h_arg_3506, hh']
      ring
    have h_ne_zero_112 : algebraMap ℤ ℚ k₁ ≠ 0 := fun h => hk₁ (h_inj_67 (by rw [h, map_zero]))
    have h_loc_9435 : F₁ ≠ 0 := by
      rintro rfl
      rw [Polynomial.map_zero] at hF₁
      exact mul_ne_zero (C_ne_zero.2 h_ne_zero_112) h_ne_zero_512 hF₁.symm
    set G := C linear_approximation_filter * F₁
    have hne_106 : G ≠ 0 := mul_ne_zero (C_ne_zero.2 h_loc_10353) h_loc_9435
    have h_le_8386 : G.natDegree < F.natDegree := by
      have e1 : F₁.natDegree = F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective h_inj_67 F₁, hF₁, natDegree_C_mul h_ne_zero_112]
      have e2 : F.natDegree = z.natDegree + F₁'.natDegree := by
        rw [← natDegree_map_eq_of_injective h_inj_67 F, h_arg_3506, natDegree_mul h_loc_8439 h_ne_zero_512]
      have spe_100 : G.natDegree ≤ F₁.natDegree := natDegree_C_mul_le _ _
      omega
    have hfix : ∀ w, (π ^ j) (aeval π G (f w)) = aeval π G (f w) := by
      intro w
      have h1 : aeval π ((X ^ j - 1) * G) (f w) = 0 := by
        have e : (X ^ j - 1) * G = C k₁ * H * F := by
          simp only [G]
          linear_combination hrel
        rw [e, map_mul, Module.End.mul_apply, h_loc_4252, map_zero]
      rw [map_mul, Module.End.mul_apply] at h1
      simpa [sub_eq_zero] using h1
    have h_loc_13710 : (Set.range ((aeval π G).toAddMonoidHom.comp f)).Finite := by
      refine (finite_fixed_points_of_frobenius_iterate c hπ hq hj).subset ?_
      rintro _ ⟨w, rfl⟩
      exact hfix w
    have h_loc_2234 : ∀ w, aeval π G (f w) = 0 := fun w =>
      map_eq_zero_of_finite_range _ height_ratio_le h_loc_13710 w
    exact absurd (stable_subspace_of_commuting_span G hne_106 h_loc_2234) (not_le.2 h_le_8386)

end Corollaries_1.LogCotangent_1
