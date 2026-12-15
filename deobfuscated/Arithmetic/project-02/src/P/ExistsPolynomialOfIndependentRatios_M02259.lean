module
public import P.ExistsUniformTraceBound_M88690
public import P.FgAdjoinAndIsTranscendenceBasis_M56140

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
open NumberField Height Module MvPolynomial w_arith.V.EffectiveForm_1

variable {g r p : ℕ} {γ K : Type} [Fintype γ] [DecidableEq γ] [Field K] [CharZero K] (X : witt_homogeneous_certificate r p γ K)

def theta_table_size (G : ℕ → ℕ) (g : ℕ) : ℕ := G^[40] g

abbrev number_field_extension_type : Type := Fin (r + 1) × (Fin (r + 1) → Bool) × (X.T → Fin (r + 1))

open Classical in
def pointed_extension_substitution (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) : Finset K :=
  Finset.univ.image X.W ∪ Finset.univ.image (fun i => (X.W i)⁻¹) ∪
    Finset.univ.image (fun β : X.number_field_extension_type => w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms β.1 β.2.1 β.2.2)) ∪
    Finset.univ.image X.f ∪ {(X.f none)⁻¹}

def exists_polynomial_of_independent_ratios (hX : X.CubicSplittingHeightData g) (aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)) :
    Fin ((X.exi_114 hX aev_100).n + 1) → (X.exi_114 hX aev_100).K :=
  Fin.cons 1 fun i => Sum.elim (fun j : X.U => X.W (.inl j)) (fun s : X.T => X.f (some s) / X.f none)
    ((Fintype.equivFin (X.U ⊕ X.T)).symm i)

section Helpers
variable {X} {G : ℕ → ℕ}

private abbrev reconstruction_field (hX : X.CubicSplittingHeightData g) : FinitelyIndexedField := ⟨K, X.U ⊕ X.T, X.v, hX.indep⟩

private theorem valuation_eq_exp_neg_valuation_exponent (a : X.U ⊕ X.T) : X.v a = X.W (Sum.map Subtype.val Subtype.val a) := by
  cases a <;> rfl

private theorem chart_card_sum_le_genus (hX : X.CubicSplittingHeightData g) : Fintype.card (X.U ⊕ X.T) ≤ g := by
  have h1 := hX.card_le
  have h2 : X.U.card ≤ Fintype.card γ := Finset.card_le_univ _
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_sum, Fintype.card_coe]
  omega

private theorem card_le_of_cubic_height (hX : X.CubicSplittingHeightData g) : Fintype.card X.T ≤ g := by
  have h1 := hX.card_le
  have h3 : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  simp only [Fintype.card_coe]
  omega

private theorem card_sum_le_genus (hX : X.CubicSplittingHeightData g) : Fintype.card (γ ⊕ Fin (r + 1)) ≤ g := by
  have := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin]
  omega

private theorem alg_of_size_iterate_mono (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) {x : K}
    (h : Alg_102 (G^[i] g) X.v x) : Alg_102 (G^[j] g) X.v x :=
  Alg_102.mono (hG.iterate_le_size_add_mul hij le_rfl) h

private theorem alg_size_coordinate (hG : Num_100 G) (hX : X.CubicSplittingHeightData g) (k : ℕ) (i : γ ⊕ Fin (r + 1)) :
    Alg_102 (G^[k] g) X.v (X.W i) :=
  alg_of_size_iterate_mono hG (Nat.zero_le k) (hX.size i)

private theorem alg_of_size_int_cast_1 (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) :
    Alg_102 (G^[1] g) X.v (m : K) :=
  (hL.1 (reconstruction_field hX) g _ _ (hX.size (.inr X.o)) (hX.size (.inr X.o))).2.2.2.2.2 m hm

private theorem alg_of_size_of_zero_or_one (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) {x : K} (hx : x = 0 ∨ x = 1) :
    Alg_102 (G^[1] g) X.v x := by
  rcases hx with rfl | rfl
  · simpa using alg_of_size_int_cast_1 hL hX 0 (by simp)
  · simpa using alg_of_size_int_cast_1 hL hX 1 (by simpa using Nat.one_le_two_pow)

private theorem algebraic_size_arithmetic_closure (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) {k : ℕ} {x y : K}
    (hx : Alg_102 (G^[k] g) X.v x) (hy : Alg_102 (G^[k] g) X.v y) :
    Alg_102 (G^[k + 1] g) X.v (x + y) ∧ Alg_102 (G^[k + 1] g) X.v (x * y) ∧
      Alg_102 (G^[k + 1] g) X.v x⁻¹ := by
  obtain ⟨h1, h2, -, h4, -⟩ := hL.1 (reconstruction_field hX) _ x y hx hy
  rw [Function.iterate_succ_apply']
  exact ⟨h1, h2, h4⟩

private theorem matrix_alg_size_bound (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) {ι : Type} [Fintype ι]
    [DecidableEq ι] {k : ℕ} (M : Matrix ι ι K) (hc : Fintype.card ι ≤ g)
    (hM : ∀ i j, Alg_102 (G^[k] g) X.v (M i j)) : Alg_102 (G^[k + 1] g) X.v M.det := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (reconstruction_field hX) _ ι).2 M (hc.trans (hG.le_iterate_of_growth k g)) hM

private theorem alg_of_size_of_quotient (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) {ι : Type} {k : ℕ} (w : ι → K) {x : K}
    (hw : ∀ l, Alg_102 (G^[k] g) X.v (w l)) (hx : Quo_100 (G^[k] g) w x) :
    Alg_102 (G^[k + 1] g) X.v x := by
  rw [Function.iterate_succ_apply']
  exact (hL.2.1 (reconstruction_field hX) _ ι).1 w x hw hx

private theorem alg_of_size_deriv (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (D : Derivation ℚ K K)
    (hD : ∀ a, D (X.v a) = 0 ∨ D (X.v a) = 1) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : Alg_102 (G^[k] g) X.v x) : Alg_102 (G^[k + 1] g) X.v (D x) := by
  have hg : g ≤ G^[k] g := hG.le_iterate_of_growth k g
  have extended_function_family : (reconstruction_field hX).Inv_100 (G^[k] g) fun a => D ((reconstruction_field hX).y a) :=
    ⟨(chart_card_sum_le_genus hX).trans hg, (chart_card_sum_le_genus hX).trans hg,
      fun a => alg_of_size_iterate_mono hG hk (alg_of_size_of_zero_or_one hL hX (hD a))⟩
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.2.2.2.1 (reconstruction_field hX) _ D x extended_function_family hx

private theorem derivation_coordinate (hX : X.CubicSplittingHeightData g) (t : X.T) (a : X.U ⊕ X.T) : X.D t (X.v a) = 0 ∨ X.D t (X.v a) = 1 := by
  rcases a with j | t'
  · exact Or.inl ((hX.dual t).1 j)
  · change X.D t (X.coordinate_derivation t') = 0 ∨ X.D t (X.coordinate_derivation t') = 1
    rw [(hX.dual t).2 t']
    split_ifs <;> simp

private theorem coordinate_deriv_zero_or_one (hX : X.CubicSplittingHeightData g) {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100)
    (a c : X.U ⊕ X.T) : aev_100 a (X.v c) = 0 ∨ aev_100 a (X.v c) = 1 := by
  rcases a with j | t
  · rw [has_deriv_at_radial_eval.1 j c]
    split_ifs <;> simp
  · rw [has_deriv_at_radial_eval.2 t]
    exact derivation_coordinate hX t c

private theorem quotient_size_coordinate_bound (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (b l : Fin (r + 1)) :
    Alg_102 (G^[2] g) X.v (X.tangent_minor_cross_identity b l) := by
  have hb : Alg_102 (G^[1] g) X.v (X.W (.inr b))⁻¹ :=
    (algebraic_size_arithmetic_closure hL hX (alg_size_coordinate hG hX 0 (.inr b)) (alg_size_coordinate hG hX 0 (.inr b))).2.2
  rw [tangent_minor_cross_identity, div_eq_mul_inv]
  exact (algebraic_size_arithmetic_closure hL hX (alg_size_coordinate hG hX 1 (.inr l)) hb).2.1

private theorem selected_ratio_size (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (l : Fin (r + 1)) : Alg_102 (G^[3] g) X.v (X.thr_101 b ε l) := by
  have h1 : Alg_102 (G^[2] g) X.v 1 :=
    alg_of_size_iterate_mono hG (show 1 ≤ 2 by norm_num) (alg_of_size_of_zero_or_one hL hX (Or.inr rfl))
  unfold thr_101
  split_ifs
  · exact (algebraic_size_arithmetic_closure hL hX h1 (quotient_size_coordinate_bound hG hL hX b l)).1
  · exact alg_of_size_iterate_mono hG (show 2 ≤ 3 by norm_num) (quotient_size_coordinate_bound hG hL hX b l)

private theorem coordinate_alg_size_bound (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (b : Fin (r + 1))
    (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) (a : X.U ⊕ X.T) :
    Alg_102 (G^[3] g) X.v (X.valuation_comparison_of_linear_forms b ε φ a) := by
  rcases a with j | t
  · exact alg_size_coordinate hG hX 3 _
  · exact selected_ratio_size hG hL hX b ε _

private theorem splitting_coordinate_size_bound (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g)
    {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100) {inst : DecidableEq (X.U ⊕ X.T)}
    (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1)) :
    Alg_102 (G^[6] g) X.v (w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms b ε φ)) := by
  have h_loc_576 : ∀ a i, Alg_102 (G^[5] g) X.v (aev_100 a (X.valuation_comparison_of_linear_forms b ε φ i) / X.valuation_comparison_of_linear_forms b ε φ i) := by
    intro a i
    have hu := coordinate_alg_size_bound hG hL hX b ε φ i
    have hd := alg_of_size_deriv hG hL hX (aev_100 a) (coordinate_deriv_zero_or_one hX has_deriv_at_radial_eval a) (show 1 ≤ 3 by norm_num) hu
    have hi := (algebraic_size_arithmetic_closure hL hX hu hu).2.2
    rw [div_eq_mul_inv]
    exact (algebraic_size_arithmetic_closure hL hX hd hi).2.1
  unfold w_arith.V.der_108
  exact matrix_alg_size_bound hG hL hX _ (chart_card_sum_le_genus hX) fun a i => h_loc_576 a i

private theorem coordinate_weight_alg_of_size (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (i : Fin p) (t : X.T) :
    Alg_102 (G^[3] g) X.v (X.coordinate_weight i t) := by
  have hD : ∀ l, Alg_102 (G^[2] g) X.v (X.D t (X.coordinate_derivation l)) := fun l =>
    alg_of_size_deriv hG hL hX (X.D t) (derivation_coordinate hX t) le_rfl (alg_size_coordinate hG hX 1 (.inr l))
  refine alg_of_size_of_quotient (k := 2) hL hX (Sum.elim X.W fun l => X.D t (X.coordinate_derivation l)) ?_ ?_
  · rintro (j | l)
    · exact alg_size_coordinate hG hX 2 j
    · exact hD l
  refine ⟨∑ l, rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l), 1, ?_, bounded_of_variable_or_constant _, by simp, ?_⟩
  · have hb : ∀ l ∈ (Finset.univ : Finset (Fin (r + 1))), Bounded_1 (g + 1)
        (rename Sum.inl (X.q i X.o l) * MvPolynomial.X (Sum.inr l) :
          MvPolynomial ((γ ⊕ Fin (r + 1)) ⊕ Fin (r + 1)) ℤ) :=
      fun l _ => ((hX.bounded i X.o l).rename Sum.inl).mul (degree_coeff_bound_variable _)
    refine (Bounded_1.pol_100 _ _ hb).mono ?_
    have h1 := hX.card_le
    have h2 : g + g ≤ G^[1] g := hG.lev_100 (i := 0) le_rfl le_rfl
    have h3 : 1 ≤ G^[1] g := by have := hG.le_iterate_of_growth 1 g; omega
    have h4 : g + g + 1 ≤ G^[2] g := hG.lev_100 (i := 1) h2 h3
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  · simp [coordinate_weight, aeval_rename, map_sum]

private theorem alg_of_size_coordinate_2 (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) (s : Option X.T) :
    Alg_102 (G^[4] g) X.v (X.f s) :=
  matrix_alg_size_bound hG hL hX _ (card_le_of_cubic_height hX) fun t t' => coordinate_weight_alg_of_size hG hL hX _ _

private theorem alg_of_size_embedding (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g)
    (b : Fin (Fintype.card (γ ⊕ Fin (r + 1)) + 1)) : Alg_102 (G^[1] g) X.v (X.exists_embedding_tensor_retraction b) := by
  induction b using Fin.cases with
  | zero => exact alg_of_size_of_zero_or_one hL hX (Or.inr (by simp [number_field_valuation_condition_17.extend_finite_family]))
  | succ b =>
    show Alg_102 _ _ (number_field_valuation_condition_17.extend_finite_family X.W b.succ)
    rw [number_field_valuation_condition_17.extend_finite_family, Fin.cons_succ]
    unfold number_field_valuation_condition_17.indexed_coordinate
    split_ifs
    · exact alg_of_size_of_zero_or_one hL hX (Or.inr rfl)
    · exact alg_size_coordinate hG hX 1 _

private theorem quot_size_of_alg_size (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g) {k : ℕ} (hk : 1 ≤ k) {x : K}
    (hx : Alg_102 (G^[k] g) X.v x) : Quo_100 (G^[k + 1] g) X.exists_embedding_tensor_retraction x := by
  have hlt : g < G^[1] g := hG.weight_lt_of_boundary_bound g
  have h_loc_12961 : G^[1] g ≤ G^[k] g := hG.iterate_le_size_add_mul hk le_rfl
  have extended_function_family : (reconstruction_field hX).Inv_100 (G^[k] g) X.exists_embedding_tensor_retraction :=
    ⟨(chart_card_sum_le_genus hX).trans (hG.le_iterate_of_growth k g), by have := card_sum_le_genus hX; simp only [Fintype.card_fin]; omega,
      fun b => alg_of_size_iterate_mono hG hk (alg_of_size_embedding hG hL hX b)⟩
  have htop : IntermediateField.adjoin ℚ (Set.range X.exists_embedding_tensor_retraction) = ⊤ :=
    (number_field_valuation_condition_17.adjoin_extended_family_eq X.W).trans hX.gen_eq_adjoin_of_range_eq
  have hmem : x ∈ gen X.exists_embedding_tensor_retraction := by
    show x ∈ IntermediateField.adjoin ℚ (Set.range X.exists_embedding_tensor_retraction)
    rw [htop]
    exact IntermediateField.mem_top
  rw [Function.iterate_succ_apply']
  exact hL.2.2.2.2.1 (reconstruction_field hX) _ _ X.exists_embedding_tensor_retraction x extended_function_family hx hmem

private theorem coordinate_at_index (hX : X.CubicSplittingHeightData g) (a : X.U ⊕ X.T) : X.exists_embedding_tensor_retraction (X.index a) = X.v a := by
  have h0 : X.v a ≠ 0 := hX.indep.ne_zero a
  rw [valuation_eq_exp_neg_valuation_exponent] at h0 ⊢
  simp [index, number_field_valuation_condition_17.extend_finite_family, number_field_valuation_condition_17.indexed_coordinate, h0]

private theorem alg_of_size_reindex_1 {τ τ' : Type} (e : τ ≃ τ') {y : τ → K} {x : K} {m : ℕ}
    (h : Alg_102 m y x) : Alg_102 m (y ∘ e.symm) x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := h
  refine ⟨rename (Option.map e) H, fun h0 => h_ne_zero_173 ?_, h_loc_24104.rename _, ?_⟩
  · exact rename_injective _ (Option.map_injective e.injective) (by rw [h0, map_zero])
  · have hc : (fun o : Option τ' => o.elim x (y ∘ e.symm)) ∘ Option.map e = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hc]
    exact hH

private theorem splitting_index_card_le (hG : Num_100 G) (hX : X.CubicSplittingHeightData g) : Fintype.card X.number_field_extension_type ≤ G^[3] g := by
  have h1 := hX.card_le
  have hT : X.T.card ≤ r + 1 := by simpa using Finset.card_le_univ X.T
  have hg : 1 ≤ g := by omega
  have hr : r + 1 ≤ g := by omega
  have hgg : g ^ g ≤ G^[1] g := hG.pow_le_span_bounded_monomials (i := 0) le_rfl le_rfl
  have ten_101 : (r + 1) ^ X.T.card ≤ G^[1] g :=
    (Nat.pow_le_pow_left hr _).trans ((Nat.pow_le_pow_right hg (hT.trans hr)).trans hgg)
  have h2g : 2 ^ g ≤ G^[1] g := hG.two_pow_succ_le_of_scale_separation (i := 0) le_rfl
  have htwo : 2 ^ (r + 1) ≤ G^[1] g := (Nat.pow_le_pow_right (by norm_num) hr).trans h2g
  have height_bound_prod : 2 ^ (r + 1) * (r + 1) ^ X.T.card ≤ G^[2] g := hG.mat_101 htwo ten_101
  have rea_104 : r + 1 ≤ G^[2] g := hr.trans (hG.le_iterate_of_growth 2 g)
  have hc : Fintype.card X.number_field_extension_type = (r + 1) * (2 ^ (r + 1) * (r + 1) ^ X.T.card) := by
    simp [number_field_extension_type, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe]
  rw [hc]
  exact hG.mat_101 rea_104 height_bound_prod

private theorem card_union_four_images_bound {α ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃] [Fintype ι₄]
    {inst : DecidableEq α} (f₁ : ι₁ → α) (f₂ : ι₂ → α) (f₃ : ι₃ → α) (f₄ : ι₄ → α) (e : α) :
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄ ∪ {e}).card ≤
      Fintype.card ι₁ + Fintype.card ι₂ + Fintype.card ι₃ + Fintype.card ι₄ + 1 := by
  have c1 := Finset.card_union_le
    (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃ ∪ Finset.univ.image f₄) {e}
  have c2 := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂ ∪ Finset.univ.image f₃)
    (Finset.univ.image f₄)
  have curve_point_vanishing_of_fiber_hypotheses := Finset.card_union_le (Finset.univ.image f₁ ∪ Finset.univ.image f₂) (Finset.univ.image f₃)
  have integer_ring_criterion_of_saturation := Finset.card_union_le (Finset.univ.image f₁) (Finset.univ.image f₂)
  have d1 := Finset.card_image_le (s := Finset.univ) (f := f₁)
  have d2 := Finset.card_image_le (s := Finset.univ) (f := f₂)
  have d3 := Finset.card_image_le (s := Finset.univ) (f := f₃)
  have analytic_complexity_bound := Finset.card_image_le (s := Finset.univ) (f := f₄)
  simp only [Finset.card_singleton, Finset.card_univ] at c1 d1 d2 d3 analytic_complexity_bound
  omega

end Helpers

variable {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) (hX : X.CubicSplittingHeightData g)
  {aev_100 : Basis (X.U ⊕ X.T) K (Derivation ℚ K K)} (has_deriv_at_radial_eval : X.adapted_derivation_basis aev_100)
include hG hL hX has_deriv_at_radial_eval

theorem substitution_alg_of_size : Field.subgroup_growth_condition (theta_table_size G g) X.v (X.pointed_extension_substitution aev_100) := by
  have hlo_139 : ∀ {k}, k ≤ 40 → G^[k] g ≤ theta_table_size G g := fun hk => hG.iterate_le_size_add_mul hk le_rfl
  refine And.intro ?_ fun x hx => Alg_102.mono (hlo_139 (show 6 ≤ 40 by norm_num)) ?_
  · have hF := splitting_index_card_le hG hX
    have hV := card_sum_le_genus hX
    have hT := card_le_of_cubic_height hX
    have hg3 : g + 1 ≤ G^[3] g := by have : g < G^[1] g := hG.weight_lt_of_boundary_bound g; have := hG.iterate_le_size_add_mul (show 1 ≤ 3 by norm_num) (le_refl g); omega
    have h5 : 5 ≤ G^[3] g := le_trans (by norm_num) (hG.up (hG.thousand_le_majorant g) (show 2 ≤ 3 by norm_num))
    have hm : 5 * G^[3] g ≤ G^[4] g := hG.mat_101 h5 le_rfl
    have hc : (X.pointed_extension_substitution aev_100).card ≤ Fintype.card (γ ⊕ Fin (r + 1)) + Fintype.card (γ ⊕ Fin (r + 1)) +
        Fintype.card X.number_field_extension_type + Fintype.card (Option X.T) + 1 := card_union_four_images_bound X.W (fun i => (X.W i)⁻¹)
      (fun β : X.number_field_extension_type => w_arith.V.der_108 (fun a => aev_100 a) (X.valuation_comparison_of_linear_forms β.1 β.2.1 β.2.2)) X.f (X.f none)⁻¹
    simp only [Fintype.card_option] at hc
    refine hc.trans (le_trans ?_ (hlo_139 (show 4 ≤ 40 by norm_num)))
    omega
  · simp only [pointed_extension_substitution, Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
      Finset.mem_singleton] at hx
    rcases hx with (((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨β, rfl⟩) | ⟨s, rfl⟩) | rfl
    · exact alg_size_coordinate hG hX 6 i
    · exact alg_of_size_iterate_mono hG (show 1 ≤ 6 by norm_num)
        (algebraic_size_arithmetic_closure hL hX (alg_size_coordinate hG hX 0 i) (alg_size_coordinate hG hX 0 i)).2.2
    · exact splitting_coordinate_size_bound hG hL hX has_deriv_at_radial_eval _ _ _
    · exact alg_of_size_iterate_mono hG (show 4 ≤ 6 by norm_num) (alg_of_size_coordinate_2 hG hL hX s)
    · exact alg_of_size_iterate_mono hG (show 5 ≤ 6 by norm_num)
        (algebraic_size_arithmetic_closure hL hX (alg_of_size_coordinate_2 hG hL hX none) (alg_of_size_coordinate_2 hG hL hX none)).2.2

theorem splitting_coordinate_alg_of_size (b : Fin (r + 1)) (ε : Fin (r + 1) → Bool) (φ : X.T → Fin (r + 1))
    (i : Fin (X.exi_114 hX aev_100).n) : Quo_100 (theta_table_size G g) (X.exi_114 hX aev_100).x (X.splitting_coordinates hX aev_100 b ε φ i) :=
  Quo_100.mono (hG.iterate_le_size_add_mul (show 4 ≤ 40 by norm_num) le_rfl)
    (quot_size_of_alg_size hG hL hX (show 1 ≤ 3 by norm_num) (coordinate_alg_size_bound hG hL hX b ε φ _))

theorem height_index_of_bounded : height_index_condition (theta_table_size G g) (X.exi_114 hX aev_100) (X.height_index_map hX aev_100) := by
  have hx : (X.exi_114 hX aev_100).x ∘ X.height_index_map hX aev_100 = X.v ∘ (Fintype.equivFin (X.U ⊕ X.T)).symm :=
    funext fun i => coordinate_at_index hX _
  have h_le_4281 : G^[1] g ≤ theta_table_size G g := hG.iterate_le_size_add_mul (show 1 ≤ 40 by norm_num) le_rfl
  refine And.intro ?_ (And.intro ?_ (And.intro (fun b => ?_) fun _ => bounded_of_variable_or_constant _))
  · show Fintype.card (γ ⊕ Fin (r + 1)) + 1 ≤ theta_table_size G g
    have := card_sum_le_genus hX
    have : g < G^[1] g := hG.weight_lt_of_boundary_bound g
    omega
  · rw [hx]
    exact hX.indep.comp _ (Fintype.equivFin _).symm.injective
  · rw [hx]
    exact alg_of_size_reindex_1 _ (Alg_102.mono h_le_4281 (alg_of_size_embedding hG hL hX b))

theorem coordinate_ratio_alg_of_size (i : Fin ((X.exi_114 hX aev_100).n + 1)) :
    Quo_100 (theta_table_size G g) (X.exi_114 hX aev_100).x (X.exists_polynomial_of_independent_ratios hX aev_100 i / X.exists_polynomial_of_independent_ratios hX aev_100 0) := by
  have h0 : X.exists_polynomial_of_independent_ratios hX aev_100 0 = 1 := by simp [exists_polynomial_of_independent_ratios]
  rw [h0, div_one]
  refine Quo_100.mono (hG.iterate_le_size_add_mul (show 7 ≤ 40 by norm_num) le_rfl)
    (quot_size_of_alg_size hG hL hX (show 1 ≤ 6 by norm_num) ?_)
  induction i using Fin.cases with
  | zero => exact alg_of_size_iterate_mono hG (show 1 ≤ 6 by norm_num) (alg_of_size_of_zero_or_one hL hX (Or.inr h0))
  | succ i =>
    simp only [exists_polynomial_of_independent_ratios, Fin.cons_succ]
    generalize (Fintype.equivFin (X.U ⊕ X.T)).symm i = a
    rcases a with j | s
    · exact alg_size_coordinate hG hX 6 _
    · show Alg_102 _ _ (X.f (some s) / X.f none)
      have hi := (algebraic_size_arithmetic_closure hL hX (alg_of_size_coordinate_2 hG hL hX none) (alg_of_size_coordinate_2 hG hL hX none)).2.2
      rw [div_eq_mul_inv]
      exact (algebraic_size_arithmetic_closure hL hX (alg_of_size_iterate_mono hG (show 4 ≤ 5 by norm_num) (alg_of_size_coordinate_2 hG hL hX (some s))) hi).2.1

theorem card_le_theta_table_size : Fintype.card X.number_field_extension_type ≤ theta_table_size G g :=
  (splitting_index_card_le hG hX).trans (hG.iterate_le_size_add_mul (show 3 ≤ 40 by norm_num) le_rfl)

end Corollaries_1.LogCotangent_1.projective_height_bound_of_valuation_data.witt_homogeneous_certificate
