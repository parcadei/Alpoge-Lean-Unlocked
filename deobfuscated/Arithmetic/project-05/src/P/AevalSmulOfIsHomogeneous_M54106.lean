module
public import P.NumberFieldValuationHypothesis_M82260
public import P.OneMatrixAction_M60378

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.valuation_radius_bound_one_criterion
open MvPolynomial HomogeneousCoefficientSystem

private theorem aeval_smul_of_is_homogeneous {R T σ : Type} [CommSemiring R] [CommSemiring T] [Algebra R T]
    [Fintype σ] {p : MvPolynomial σ R} {e : ℕ} (hp : p.IsHomogeneous e) (u : T) (x : σ → T) :
    aeval (u • x) p = u ^ e * aeval x p := by
  classical
  simp only [aeval_eq_eval₂Hom, coe_eval₂Hom, eval₂_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have exists_weighted_homogeneous_monic_relation : ∑ i, d i = e := by
    have := hp (mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, exists_weighted_homogeneous_monic_relation]
  ring

theorem base_change_at_identity (S : SmoothHomogeneousPresentation) {K : Type} [Field K] [Algebra S.k K] [Algebra S.E K] [IsScalarTower S.k S.E K] {P : S.G.FieldValuedPoint K}
    {o : Fin (S.r + 1)} {ξ : Fin (S.r + 1) → K} (h_loc_17812 : P.BaseChangeCompatibility ξ) (h_loc_23709 : ξ o = 1) {s : S.G.FieldValuedPoint S.E}
    (τ : K →ₐ[S.E] K) (hτ : S.G.map S.homogeneous (τ.restrictScalars S.k) P = P + S.const K s)
    {a b : MvPolynomial (Fin (S.r + 1)) S.E} (hab : τ (aeval ξ a / aeval ξ b) = aeval ξ a / aeval ξ b)
    {p : S.G.FieldValuedPoint S.E} {x y : Fin (S.r + 1) → S.E} (hp : p.BaseChangeCompatibility x)
    (hrel : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval ξ q = 0 → eval x q = 0) (hy : (p + s).BaseChangeCompatibility y)
    (hyo : y o = 1) (hbx : eval x b ≠ 0) (hby : eval y b ≠ 0) :
    eval x a / eval x b = eval y a / eval y b := by
  classical
  have h_loc_25016 : aeval ξ b ≠ 0 := fun h => hbx (hrel b h)
  have hxo : x o = 1 := by
    have h := hrel (X o - 1) (by simp [h_loc_23709])
    simpa [sub_eq_zero] using h
  let A := (aeval ξ : MvPolynomial (Fin (S.r + 1)) S.E →ₐ[S.E] K).range
  obtain ⟨φ, hφ⟩ := intermediate_field_condition_108.exists_range_hom (E := S.E) ξ x fun q hq => hrel q hq
  obtain ⟨J, blo_104, hc⟩ := S.exists_joint_measure_of_steps A.val Subtype.val_injective φ
  let h_mem_1825 : Fin (S.r + 1) → A := fun l => ⟨ξ l, X l, aeval_X ξ l⟩
  have h_loc_14338 : (fun l => φ (h_mem_1825 l)) = x := funext hφ
  have hPp : (P, p) ∈ J := (blo_104 P p).2 ⟨h_mem_1825, h_loc_17812, by rw [h_loc_14338]; exact hp⟩
  have hconst : S.const S.E s = s :=
    (S.G.base_change_compatibility_map S.homogeneous _ (FieldValuedPoint.base_change_compatible_rep s)).ext (by simpa using FieldValuedPoint.base_change_compatible_rep s)
  have hs : (P + S.const K s, p + s) ∈ J := by
    have h := J.add_mem hPp (hc s)
    rwa [Prod.mk_add_mk, hconst] at h
  obtain ⟨z, coordinate_height_bound_one, hz2⟩ := (blo_104 _ _).1 hs
  have h_loc_15154 : (P + S.const K s).BaseChangeCompatibility fun l => τ (ξ l) := by
    rw [← hτ]; exact S.G.base_change_compatibility_map S.homogeneous (τ.restrictScalars S.k) h_loc_17812
  obtain ⟨u, hu, hzu⟩ := h_loc_15154.exists_nonzero_smul_of_common_image coordinate_height_bound_one
  obtain ⟨v, wed_100, bounded_specialize_integer_variables⟩ := hy.exists_nonzero_smul_of_common_image hz2
  have h_loc_878 : ∀ q : MvPolynomial (Fin (S.r + 1)) S.E, aeval (fun l => τ (ξ l)) q = τ (aeval ξ q) :=
    fun q => (comp_aeval_apply ξ τ q).symm
  have h_loc_21296 : aeval (fun l => τ (ξ l)) b ≠ 0 := by
    rw [h_loc_878]; exact (map_ne_zero τ).2 h_loc_25016
  have hK : aeval ξ a * aeval (fun l => τ (ξ l)) b = aeval (fun l => τ (ξ l)) a * aeval ξ b := by
    rw [map_div₀, ← h_loc_878, ← h_loc_878, div_eq_div_iff h_loc_21296 h_loc_25016] at hab
    rw [hab]
  obtain ⟨a', h_arg_346, ha'⟩ := exists_homogenization_of_total_degree_le a o (max a.totalDegree b.totalDegree) (le_max_left _ _)
  obtain ⟨b', h_arg_1979, hb'⟩ := exists_homogenization_of_total_degree_le b o (max a.totalDegree b.totalDegree) (le_max_right _ _)
  have h_mem_984 : τ (ξ o) = 1 := by rw [h_loc_23709, map_one]
  have hA : aeval h_mem_1825 a' * aeval z b' - aeval z a' * aeval h_mem_1825 b' = 0 := by
    apply Subtype.val_injective
    have e1 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
        ((aeval w q : A) : K) = aeval (fun l => A.val (w l)) q := fun w q => comp_aeval_apply w A.val q
    simp only [Subalgebra.coe_sub, Subalgebra.coe_mul, ZeroMemClass.coe_zero, e1]
    have h_mem_2277 : (fun l => A.val (h_mem_1825 l)) = ξ := rfl
    rw [h_mem_2277, hzu, aeval_smul_of_is_homogeneous h_arg_1979, aeval_smul_of_is_homogeneous h_arg_346,
      ha' K ξ h_loc_23709, hb' K ξ h_loc_23709, ha' K _ h_mem_984, hb' K _ h_mem_984]
    linear_combination u ^ max a.totalDegree b.totalDegree * hK
  have hE := congrArg φ hA
  have e2 : ∀ w : Fin (S.r + 1) → A, ∀ q : MvPolynomial (Fin (S.r + 1)) S.E,
      φ (aeval w q) = aeval (fun l => φ (w l)) q := fun w q => comp_aeval_apply w φ q
  rw [map_sub, map_mul, map_mul, map_zero, e2, e2, e2, e2, h_loc_14338, bounded_specialize_integer_variables, aeval_smul_of_is_homogeneous h_arg_1979,
    aeval_smul_of_is_homogeneous h_arg_346, ha' S.E x hxo, hb' S.E x hxo, ha' S.E y hyo, hb' S.E y hyo] at hE
  have h_le_8635 : v ^ max a.totalDegree b.totalDegree ≠ 0 := pow_ne_zero _ wed_100
  rw [div_eq_div_iff hbx hby]
  apply mul_left_cancel₀ h_le_8635
  change v ^ _ * (aeval x a * aeval y b) = v ^ _ * (aeval y a * aeval x b)
  linear_combination hE

end Corollaries_1.LogCotangent_1.valuation_radius_bound_one_criterion
