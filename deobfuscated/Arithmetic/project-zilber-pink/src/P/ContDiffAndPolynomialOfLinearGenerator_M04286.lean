import P.EventuallyBoundedFamilyRelationOfMemAd_M53712

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.valuation_matrix_subring.P
open Matrix Finset Filter Topology Complex

section
variable {N n : ℕ} {A B : Type} [CommRing A] [CommRing B] {P : BoundedMatrixComparison A N n} {P' : BoundedMatrixComparison B N n} {φ : A →+* B}
  {𝒬 : Finset (MvPolynomial (Fin N) ℤ)} (up : P.bounded_lattice_pairs_of_mem φ 𝒬 P')
include up
theorem map_glued_data (w : List (Fin n)) (b : Fin n) : φ ∘ P.exists_glued_residue_data w b = P'.exists_glued_residue_data w b := by
  obtain ⟨-, mem_subfield_of_algebraic_sequence, -, -, h_loc_20248⟩ := up
  induction w with
  | nil => exact (congrFun mem_subfield_of_algebraic_sequence b).symm
  | cons i w ih => exact funext fun k => (map_add φ _ _).trans (congrArg₂ _ (((h_loc_20248 i).2.2 _).symm.trans
      (congrArg _ (congrFun ih k))) ((φ.map_vecMul _ _ k).trans (by rw [← (h_loc_20248 i).2.1, ← BoundedMatrixComparison.exists_glued_residue_data, ih]; rfl)))
theorem affine_relations_of_mem_span (inj : Function.Injective φ) (ok : P'.AffineRelationSystem)
    (adjoin_image_eq_top_of_base_change : ∀ i, Pi.single i 1 ∈ Submodule.span A {r | ∃ w b, r = P.exists_glued_residue_data w b}) : P.AffineRelationSystem := by
  have tendsto_diagonal_of_uniform := map_glued_data up
  obtain ⟨u1, mem_subfield_of_algebraic_sequence, triple_sub_one_mul_eq_zero, -, h_loc_20248⟩ := up
  have m768693 : Function.Injective (φ.mapMatrix (m := Fin N)) := map_injective inj
  have dyadic_quadratic_valuation_bound : ∀ i (M : transform_compatible N A), (M.map (P.d i)).map φ = (M.map φ).map (P'.d i) := fun i M =>
    Matrix.ext fun _ _ => ((h_loc_20248 i).2.2 _).symm
  have ac : ∀ x, (matrix_relation_combine P.c x).map φ = matrix_relation_combine P'.c (φ ∘ x) := fun x => by rw [map_matrix_relation_combine, funext triple_sub_one_mul_eq_zero]
  have g := fun i => (h_loc_20248 i).2.1.symm
  refine ⟨fun i j => ⟨inj ?_, fun a => inj ?_⟩, ⟨fun i j k => inj ?_, fun i j => m768693 ?_⟩, ⟨m768693 ?_, map_injective inj ?_⟩,
    fun i j => m768693 ?_, fun i j => m768693 ?_, fun i b => inj ?_, eq_top_iff.2 fun v _ => pi_eq_sum_univ' v ▸
      sum_mem fun i _ => Submodule.smul_mem _ _ (adjoin_image_eq_top_of_base_change i)⟩
  · rw [← (h_loc_20248 i).2.2, ← (h_loc_20248 j).1, (ok.dt i j).1]; split_ifs <;> simp
  · simp only [← (h_loc_20248 _).2.2, (ok.dt i j).2]
  · simpa only [triple_sub_one_mul_eq_zero, map_apply, map_neg] using ok.lie.1 i j k
  · refine Eq.trans ?_ (ac fun k => P.c i k j).symm
    simp only [map_sub, map_mul, RingHom.mapMatrix_apply, ← triple_sub_one_mul_eq_zero]
    rw [ok.lie.2, triple_sub_one_mul_eq_zero i]; rfl
  · simpa only [map_pow, RingHom.mapMatrix_apply, ac, ← u1] using ok.transfer_invariant_valuation_predicate.1
  · simpa only [Matrix.map_mul, Matrix.map_neg _ (map_neg φ), ac, ← u1, ← mem_subfield_of_algebraic_sequence] using ok.transfer_invariant_valuation_predicate.2
  · simp only [map_sub, map_mul, map_add, RingHom.mapMatrix_apply, ac, dyadic_quadratic_valuation_bound, g, ← triple_sub_one_mul_eq_zero, ok.aev_100]
    rw [← g]; rfl
  · simp only [map_sub, map_mul, RingHom.mapMatrix_apply, dyadic_quadratic_valuation_bound, g, ok.is_algebraic_of_forall_valuation_subrings]
  · rw [φ.map_dotProduct, tendsto_diagonal_of_uniform, ← u1, ok.translated_coordinate_estimate]; split_ifs <;> simp
end

theorem bounded_generated_family_transfer : intermediate_field_boundedness := fun N n B _ P' 𝒬 ok => by
  classical
  choose m z r e using fun i : Fin N => Submodule.mem_span_set'.1 (ok.gen.ge trivial : Pi.single i 1 ∈ _)
  let S : Set B := Set.range P'.t ∪ Set.range (fun p : _ × _ × _ => P'.c p.1 p.2.1 p.2.2) ∪ Set.range P'.h ∪
    Set.range (fun p : _ × _ × _ => P'.Γ p.1 p.2.1 p.2.2) ∪ Set.range (fun p : _ × _ => P'.l p.1 p.2) ∪
    Set.range (fun p : Σ i, Fin (m i) => z p.1 p.2) ∪ 𝒬.biUnion fun Q => (P'.τ Q).coeffs
  refine ⟨(Set.toFinite S).toFinset, fun A _ φ inj hS st => ?_⟩
  have σ : ∀ a ∈ S, ∃ x, φ x = a := fun a h => hS a ((Set.Finite.mem_toFinset _).2 h)
  choose t ht using fun i => σ (P'.t i) (by simp [S])
  choose c hc using fun i j k => σ (P'.c i j k) (.inl (.inl (.inl (.inl (.inl (.inr ⟨(i, j, k), rfl⟩))))))
  choose h hh using fun i => σ (P'.h i) (by simp [S])
  choose Γ hΓ using fun i j k => σ (P'.Γ i j k) (.inl (.inl (.inl (.inr ⟨(i, j, k), rfl⟩))))
  choose l hl using fun i j => σ (P'.l i j) (.inl (.inl (.inr ⟨(i, j), rfl⟩)))
  choose y hy using fun i j => σ (z i j) (.inl (.inr ⟨⟨i, j⟩, rfl⟩))
  choose! τ hτ using fun Q (a : Q ∈ 𝒬) => (MvPolynomial.mem_range_map_iff_coeffs_subset (f := φ) (x := P'.τ Q)).2
    fun b p => σ b (.inr (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨Q, a, p⟩)))
  choose d hd using st
  let P : BoundedMatrixComparison A N n := ⟨t, fun i => .mk' (AddMonoidHom.mk' (d i) fun a b => inj (by simp only [hd, map_add])).toIntLinearMap
    fun a b => inj (by simp [hd]), fun i => of (c i), h, fun i => of (Γ i), of l, τ⟩
  have up : P.bounded_lattice_pairs_of_mem φ 𝒬 P' := ⟨(funext hh).symm, (Matrix.ext hl).symm, fun i => (Matrix.ext (hc i)).symm,
    fun Q a => (hτ Q a).symm, fun i => ⟨(ht i).symm, (Matrix.ext (hΓ i)).symm, fun a => (hd i a).symm⟩⟩
  refine ⟨P, affine_relations_of_mem_span up inj ok fun i => ?_, up⟩
  clear_value P
  choose w b p using fun j => (r i j).2
  refine (congrArg (· ∈ _) (funext fun k => inj ?_ : ∑ j, y i j • P.exists_glued_residue_data (w j) (b j) = Pi.single i 1)).mp
    (sum_mem fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, _, rfl⟩))
  have := congrFun (e i) k
  simp only [p, ← map_glued_data up, ← hy] at this
  simpa [Pi.single_apply, apply_ite φ] using this

theorem cont_diff_and_polynomial_of_linear_generators : field_valuation_hypothesis := fun E _ _ _ _ n ρ Q v a b h u => by
  obtain ⟨w, rfl⟩ : ∃ w, u = star v + (1 : ℂ) • star w := ⟨star u - v, by simp⟩
  obtain ⟨r, tendsto_inv_pow_at_top_zero, s⟩ := Metric.mem_nhds_iff.1 ((Continuous.tendsto' (f := fun s : ℂ => v + s • w) (by fun_prop) 0 v
    (by simp)).eventually (h.and a.eventually_analyticAt))
  have dp : ∀ {f g : ℂ → Fin n → ℂ} {z}, DifferentiableAt ℂ f z → DifferentiableAt ℂ g z →
      DifferentiableAt ℂ (fun z => f z ⬝ᵥ g z) z := fun f g =>
    DifferentiableAt.fun_sum fun i _ => (differentiableAt_pi.1 f i).mul (differentiableAt_pi.1 g i)
  have tr : ∀ z c : ℂ, c ≠ 0 → Tendsto (fun t : ℝ => z + t * c) (𝓝[≠] 0) (𝓝[≠] z) := fun z c c0 =>
    tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds,
      eventually_mem_nhdsWithin.mono fun t p => by simpa [c0] using p⟩
  have k : ∀ q : ℝ, 0 + q * I ∈ Metric.ball (0 : ℂ) r → ρ v ⬝ᵥ Q (star v + (0 + q * (-2 * I)) • star w) = 0 := fun q m => by
    have := (DifferentiableOn.analyticOnNhd (f := fun z : ℂ => ρ (v + z • w) ⬝ᵥ Q (star v + (z + q * (-2 * I)) • star w))
      (fun z e => (dp ((s e).2.differentiableAt.comp z (by fun_prop)) ((b _).comp z (by fun_prop))).differentiableWithinAt)
      Metric.isOpen_ball).eqOn_zero_of_preconnected_of_frequently_eq_zero (convex_ball _ _).isPreconnected m
      ((tr _ 1 one_ne_zero).frequently (((tr _ 1 one_ne_zero).eventually (mem_nhdsWithin_of_mem_nhds
        (Metric.isOpen_ball.mem_nhds m))).mono fun t e => Eq.trans (by
          rw [star_add, star_smul]; congr 4; simp; ring) (s e).1).frequently) (Metric.mem_ball_self tendsto_inv_pow_at_top_zero)
    simpa only [zero_smul, add_zero, Pi.zero_apply] using this
  exact (DifferentiableOn.analyticOnNhd (f := fun z : ℂ => ρ v ⬝ᵥ Q (star v + z • star w))
    (fun z _ => (dp (differentiableAt_const _) ((b _).comp z (by fun_prop))).differentiableWithinAt)
    isOpen_univ).eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
    ((tr 0 _ (by simp)).frequently (((tr 0 I I_ne_zero).eventually (mem_nhdsWithin_of_mem_nhds
      (Metric.ball_mem_nhds 0 tendsto_inv_pow_at_top_zero))).mono k).frequently) (Set.mem_univ 1)

end finite_scale_index.valuation_matrix_subring.P
