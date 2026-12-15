module
public import P.NumberFieldValuationHypothesis_M82260
public import P.DerivationExtensionCompatibility_M90429
public import P.SumSmulDerivationApply_M94372
public import P.AevalSmulOfIsHomogeneous_M55965

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial

namespace core_hypothesis_2
variable (S : SmoothHomogeneousPresentation) {K₀ : Type} [Field K₀] [Algebra S.k K₀] [Algebra S.E K₀] [IsScalarTower S.k S.E K₀]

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

private theorem homogeneous_eval_bind_smul {w : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E} {x y : Fin (S.r + 1) → S.E}
    {u : S.E} (h : (fun l => eval x (w l)) = u • y) {F : MvPolynomial (Fin (S.r + 1)) S.E} {d : ℕ}
    (hF : F.IsHomogeneous d) : eval x (bind₁ w F) = u ^ d * eval y F := by
  change aeval x (bind₁ w F) = u ^ d * aeval y F
  have h' : (fun i => aeval x (w i)) = u • y := h
  rw [aeval_bind₁, h', aeval_smul_of_is_homogeneous hF]

variable {S}
variable {ζ : Fin (S.r + 1) → K₀} {x : Fin (S.r + 1) → S.E} {J : AddSubgroup (S.G.FieldValuedPoint K₀ × S.G.FieldValuedPoint S.E)}

private theorem exists_compatible_field_point_3
    (blo_104 : ∀ (Q : S.G.FieldValuedPoint K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.FieldValuedPoint S.E, q.BaseChangeCompatibility (fun l => eval x (a l)) ∧ (Q, q) ∈ J) (c : S.G.FieldValuedPoint S.E) :
    (S.const K₀ c, c) ∈ J := by
  obtain ⟨b, hb, hcb⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)
  have hc : (S.const K₀ c).BaseChangeCompatibility fun l => aeval ζ (C (c.1.rep l)) := by
    simp only [aeval_C]
    exact S.G.base_change_compatibility_map S.homogeneous (IsScalarTower.toAlgHom S.k S.E K₀) (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)
  obtain ⟨q, hq, h_le_8361⟩ := blo_104 _ _ hc b hb (by simpa using hcb)
  have hq' : q.BaseChangeCompatibility c.1.rep := by simpa using hq
  rwa [HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext hq' (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep c)] at h_le_8361

private theorem exists_compatible_field_point_1
    (blo_104 : ∀ (Q : S.G.FieldValuedPoint K₀) (a : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E),
      Q.BaseChangeCompatibility (fun l => aeval ζ (a l)) → ∀ b, S.ω.Λ b = ∅ → eval x (a b) ≠ 0 →
        ∃ q : S.G.FieldValuedPoint S.E, q.BaseChangeCompatibility (fun l => eval x (a l)) ∧ (Q, q) ∈ J)
    {Z : S.G.FieldValuedPoint K₀} {p : S.G.FieldValuedPoint S.E} (int_109 : Z.BaseChangeCompatibility ζ) (hp : p.BaseChangeCompatibility x) {o : Fin (S.r + 1)} (hΛ : S.ω.Λ o = ∅)
    (hxo : x o = 1) : (Z, p) ∈ J := by
  obtain ⟨q, hq, h_le_8361⟩ := blo_104 Z (fun l => X l) (by simpa using int_109) o hΛ (by simp [hxo])
  have hq' : q.BaseChangeCompatibility x := by simpa using hq
  rwa [HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.ext hq' hp] at h_le_8361

end core_hypothesis_2

open core_hypothesis_2 in
theorem core_hypothesis_holds : core_hypothesis_2 := by
  intro _ _ SL complex_transform_relation AC S K _ _ _ _ P _ S₀ G₀ h_loc_5334 hG₀ o e he h0
  classical
  obtain ⟨norm_bound_galois_field_condition, _, _, _, _, Y, hY, h_mem_152⟩ := h_loc_5334.2.2.2
  have h_loc_17140 : S.point_subgroup Y = S₀ := point_subgroup_eq_of_witt_eq S h_mem_152
  have h_loc_7458 : S.ThetaRelationEmbedding Y Y := AC S norm_bound_galois_field_condition norm_bound_galois_field_condition Y Y hY (by
    rw [h_loc_17140, ← h_mem_152]
    exact (S.point_condition_iff_specialises Y Y).2 fun q d _ h => h)
  obtain ⟨K₀, _, _, _, _, Z, int_109, h_arg_3634⟩ := hG₀.2.2.2
  have h_loc_2677 : S.point_subgroup Z = G₀ := point_subgroup_eq_of_witt_eq S h_arg_3634
  obtain ⟨m, hm, h_le_6811⟩ := SmoothHomogeneousPresentation.point_subgroup_condition.exists_smul_mem_bounded_closure S hG₀
  have h_le_3432 : S₀ ≤ G₀ := fun s hs => by
    obtain ⟨s', -, rfl⟩ := h_loc_5334.2.2.1 m hm s hs
    exact h_le_6811 s' (AddSubgroup.mem_top s')
  have h_le_531 : S₀ ≤ S.point_subgroup Z := h_loc_2677 ▸ h_le_3432
  have hloc : ∀ p, p ∈ G₀ → Z.Specialises_1 S.E p := fun p hp => by
    have : p ∈ S.binary_witt_polynomials Z := by rw [h_arg_3634]; exact hp
    exact this
  have h_diff : Z.Specialises_1 S.E (0 : S.G.FieldValuedPoint S.E) := hloc 0 G₀.zero_mem
  have he1 : e o = 1 := he.2.1
  have hro : Z.1.rep o ≠ 0 := HomogeneousCoefficientSystem.FieldValuedPoint.Specialises_1.local_factor_congruence h_diff (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Z) h0
    (by rw [he1]; exact one_ne_zero)
  set ζ : Fin (S.r + 1) → K₀ := fun l => Z.1.rep l / Z.1.rep o with h_arg_9354
  have hζ : Z.BaseChangeCompatibility ζ := by
    have := (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep Z).smul (inv_ne_zero hro)
    convert this using 1
    funext l
    simp [h_arg_9354, div_eq_inv_mul]
  have h_loc_7612 : ζ o = 1 := div_self hro
  have hgen : IntermediateField.adjoin S.E (Set.range ζ) = ⊤ := SmoothHomogeneousPresentation.projective_polynomial_condition.adjoin_eq_top_of_consecutive_orders S int_109 hζ h_loc_7612
  obtain ⟨n, Ψ, hn, h_arg_10555, h_mem_1321, h_arg_12837, h_arg_1996, h_arg_12428, h_mem_1263⟩ := exists_polynomial_for_separable_fibers S SL Y hY h_loc_7458 Z int_109
  have hInv : ∀ s ∈ S₀, ∀ f : K₀ ≃ₐ[S.E] K₀,
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s →
      S.G.map S.homogeneous ((f : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ = Ψ :=
    fun s hs f hf => projective_polynomial_filtration_bound S Y hY h_loc_7458 S₀ h_mem_152 h_loc_5334.2.2.1 Z int_109 h_le_531 Ψ h_arg_1996 h_arg_12428 h_mem_1263 hs f hf
  obtain ⟨d, a, ha, h_analytic_54⟩ := exists_homogeneous_coordinate_family S hgen h_loc_7612 Ψ
  obtain ⟨l₀, h_arg_14039, hl₀⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.interior_of_base_change h_analytic_54
  obtain ⟨g₀, hg₀, x₀, hx₀, -, h_arg_4925⟩ := exists_chart_of_aeval_ne_zero S hζ h_loc_7612 (ha l₀) hl₀
  have h_mem_2523 : g₀ ∈ G₀ := by rw [h_arg_3634] at hg₀; exact hg₀
  obtain ⟨τ, hτ⟩ := SmoothHomogeneousPresentation.projective_polynomial_condition.exists_translation_action S int_109
  set σ : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨g₀, by rw [h_loc_2677]; exact h_mem_2523⟩)
  have h_loc_12784 : S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ g₀ := hτ _
  obtain ⟨J₀, h_loc_22654, h_arg_14574, h_arg_1997⟩ := exists_specialization_chart S hζ h_loc_7612 h0 he1 h_diff
  obtain ⟨w, h_loc_10036, hw0⟩ := specialization_coordinate_compatibility S hζ h_loc_7612 h0 he1 h_diff g₀
  have h_loc_9525 := base_change_restrict_scalars S hζ (σ : K₀ →ₐ[S.E] K₀) (by rw [h_loc_12784]; exact h_loc_10036) ha h_analytic_54
  rw [zero_add] at hw0
  obtain ⟨u, hu, h_loc_24253⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hx₀ hw0
  have h_ne_zero_207 : eval e (bind₁ w (a l₀)) ≠ 0 := by
    rw [homogeneous_eval_bind_smul S h_loc_24253 (ha l₀)]
    exact mul_ne_zero (pow_ne_zero _ hu) h_arg_4925
  obtain ⟨h_loc_9646, -, h_arg_2964⟩ := h_loc_22654 _ _ h_loc_9525 l₀ h_arg_14039 h_ne_zero_207
  set Φ := S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Ψ - S.const K₀ h_loc_9646 with h_arg_2180
  have h_loc_3015 : (Φ, (0 : S.G.FieldValuedPoint S.E)) ∈ J₀ := by
    have := J₀.sub_mem h_arg_2964 (exists_compatible_field_point_3 h_loc_22654 h_loc_9646)
    rwa [Prod.mk_sub_mk, sub_self] at this
  have h_loc_21626 : (Z, (0 : S.G.FieldValuedPoint S.E)) ∈ J₀ := exists_compatible_field_point_1 h_loc_22654 hζ h0 he.1 he1
  obtain ⟨f', h_arg_2709, h_arg_13363⟩ := h_arg_14574 _ _ h_loc_3015
  obtain ⟨c, hc, hce⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image h0 h_arg_13363
  obtain ⟨N, hN⟩ : ∃ N, ∀ l, (f' l).totalDegree ≤ N :=
    ⟨Finset.univ.sup fun l => (f' l).totalDegree, fun l => Finset.le_sup (f := fun l => (f' l).totalDegree) (Finset.mem_univ l)⟩
  choose F hF h_arg_13015 using fun l => exists_homogenization_of_total_degree_le (f' l) o N (hN l)
  set f : Fin (S.r + 1) → MvPolynomial (Fin (S.r + 1)) S.E := fun l => C c⁻¹ * F l with h_arg_5757
  have hfh : ∀ l, (f l).IsHomogeneous N := fun l => (hF l).C_mul _
  have h_loc_24333 : ∀ l, aeval ζ (f l) = algebraMap S.E K₀ c⁻¹ * aeval ζ (f' l) := fun l => by
    simp only [h_arg_5757, map_mul, aeval_C, h_arg_13015 l K₀ ζ h_loc_7612]
  have hfe : ∀ l, eval e (f l) = e l := fun l => by
    have h1 := h_arg_13015 l S.E e he1
    have h2 := congrFun hce l
    change eval e (F l) = eval e (f' l) at h1
    simp only [Pi.smul_apply, smul_eq_mul] at h2
    simp only [h_arg_5757, eval_mul, eval_C, h1, h2, inv_mul_cancel_left₀ hc]
  have h_loc_7081 : Φ.BaseChangeCompatibility fun l => aeval ζ (f l) := by
    have := h_arg_2709.smul (u := algebraMap S.E K₀ c⁻¹) (by simpa using hc)
    convert this using 1
    funext l
    simp [h_loc_24333 l]
  have h_loc_24793 : Φ - n • Z = S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k) (Ψ - n • Z) +
      S.const K₀ (n • g₀) - S.const K₀ h_loc_9646 := by
    rw [h_arg_2180, map_sub, map_nsmul, h_loc_12784, map_nsmul (S.const K₀), smul_add]
    abel
  have h_loc_11534 : S.ThetaRelationEmbedding Y (Φ - n • Z) := by
    rw [h_loc_24793, theta_relation_iff_differential_equations S]
    intro D
    have h1 := (theta_relation_iff_differential_equations S).1 (map_eval_substitution S h_arg_10555 σ) D
    exact (h1.add (satisfies_differential_equation.const _)).fg_adjoin_and_is_transcendence_basis (satisfies_differential_equation.const _)
  have prime_bound_le : (Φ - n • Z).Specialises_1 S.E (0 : S.G.FieldValuedPoint S.E) := by
    have := J₀.sub_mem h_loc_3015 (J₀.nsmul_mem h_loc_21626 n)
    rw [Prod.smul_mk, nsmul_zero, Prod.mk_sub_mk, sub_zero] at this
    exact h_arg_1997 _ _ this
  have h_loc_7265 : ∀ q : S.G.FieldValuedPoint S.E, (Φ - n • Z).Specialises_1 S.E q → q ∈ S₀ := fun q hq => by
    have h := complex_transform_relation S norm_bound_galois_field_condition K₀ Y (Φ - n • Z) hY h_loc_11534 q hq 0 prime_bound_le
    rw [sub_zero, h_loc_17140] at h
    exact h
  have hΦinv : ∀ s (hs : s ∈ S₀), S.G.map S.homogeneous
      (((τ (.ofAdd ⟨s, h_le_531 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Φ = Φ := by
    intro s hs
    set h_loc_16948 : K₀ ≃ₐ[S.E] K₀ := τ (.ofAdd ⟨s, h_le_531 hs⟩)
    have h_mem_2368 : S.G.map S.homogeneous ((h_loc_16948 : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z + S.const K₀ s := hτ _
    have h_loc_5321 : S.G.map S.homogeneous ((σ.symm : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z = Z - S.const K₀ g₀ := by
      have h := map_symm_map_point S σ Z
      rw [h_loc_12784, map_add, witt_hom_map_const] at h
      exact eq_sub_of_add_eq h
    have hconj : S.G.map S.homogeneous
        (((σ.trans (h_loc_16948.trans σ.symm) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := by
      simp only [field_point_map_trans, h_loc_12784, map_add, h_mem_2368, h_loc_5321, map_sub, witt_hom_map_const]
      abel
    have h := hInv s hs _ hconj
    simp only [field_point_map_trans] at h
    have h' := congrArg (S.G.map S.homogeneous ((σ : K₀ →ₐ[S.E] K₀).restrictScalars S.k)) h
    rw [homogeneous_map_symm_cancel] at h'
    rw [h_arg_2180, map_sub, h', witt_hom_map_const]
  refine ⟨n, f, hn, hfe, fun p hp x hx hxo h_arg_1241 => ?_⟩
  have h_loc_22801 := hloc p hp
  obtain ⟨J, hJ1, -, complex_real_data⟩ := exists_specialization_chart S hζ h_loc_7612 hx hxo h_loc_22801
  obtain ⟨p', hp', h_arg_6985⟩ := hJ1 Φ f h_loc_7081 o he.1 h_arg_1241
  refine ⟨p', hp', ?_, fun s hs y hy hyo h_arg_13790 => ?_⟩
  · have h_loc_19782 := exists_compatible_field_point_1 hJ1 hζ hx he.1 hxo
    have := J.sub_mem h_arg_6985 (J.nsmul_mem h_loc_19782 n)
    rw [Prod.smul_mk, Prod.mk_sub_mk] at this
    exact h_loc_7265 _ (complex_real_data _ _ this)
  · obtain ⟨w', h_arg_11935, h_arg_3041⟩ := specialization_coordinate_compatibility S hζ h_loc_7612 hx hxo h_loc_22801 s
    have h_mem_2368 : S.G.map S.homogeneous
        (((τ (.ofAdd ⟨s, h_le_531 hs⟩) : K₀ ≃ₐ[S.E] K₀) : K₀ →ₐ[S.E] K₀).restrictScalars S.k) Z =
        Z + S.const K₀ s := hτ _
    have h_cont_111 := base_change_restrict_scalars S hζ _ (by rw [h_mem_2368]; exact h_arg_11935) hfh h_loc_7081
    rw [hΦinv s hs] at h_cont_111
    obtain ⟨v, wed_100, hvy⟩ := HomogeneousCoefficientSystem.FieldValuedPoint.BaseChangeCompatibility.exists_nonzero_smul_of_common_image hy h_arg_3041
    have exi_115 : ∀ l, eval x (bind₁ w' (f l)) = v ^ N * eval y (f l) := fun l => homogeneous_eval_bind_smul S hvy (hfh l)
    obtain ⟨q, hq, h_le_8361⟩ := hJ1 Φ _ h_cont_111 o he.1 (by rw [exi_115]; exact mul_ne_zero (pow_ne_zero _ wed_100) h_arg_13790)
    have h0q := J.sub_mem h_le_8361 h_arg_6985
    rw [Prod.mk_sub_mk, sub_self] at h0q
    have hqp : q = p' := sub_eq_zero.1 (eq_zero_of_specializes_zero S (complex_real_data _ _ h0q))
    have hq' := hq.smul (inv_ne_zero (pow_ne_zero N wed_100))
    have h_loc_24996 : (fun l => eval y (f l)) = (v ^ N)⁻¹ • fun l => eval x (bind₁ w' (f l)) := by
      funext l
      simp only [exi_115, Pi.smul_apply, smul_eq_mul, inv_mul_cancel_left₀ (pow_ne_zero N wed_100)]
    rw [← hqp, h_loc_24996]
    exact hq'

end Corollaries_1.LogCotangent_1
