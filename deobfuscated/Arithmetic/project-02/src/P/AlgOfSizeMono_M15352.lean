module
public import P.TwistedDerivative_M05115
public import P.ValEqHom_M89639
public import P.Jump_M35996
public import P.EffectiveFormBoundMono_M06258

@[expose] public section

noncomputable section
namespace w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
open NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.bombieri_lang_height_hypothesis w_arith.V.weighted_order_bound w_arith.V.EffectiveHeightBounds
  w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.weighted_order_bound.Moc_101.satisfies_triangle_inequality
open Fintype (card)

namespace is_archimedean_place_1

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, bombieri_lang_height_conjecture_1.effective_form_bound_mono h hb, he⟩

theorem point_complexity_antitone {e e' : ℕ} {τ K F : Type} [Field K] [Field F] {y : τ → K} {z : FieldValuedPoint K F} (h : e ≤ e')
    (hz : point_complexity_bound e' y z) : point_complexity_bound e y z :=
  fun f hf => hz f (alg_111 h hf)

theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 1 y 0 :=
  ⟨X none, X_ne_zero _, bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _, by simp⟩

theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) : Alg_102 2 y 1 := by
  refine ⟨X none + C (-1), fun h => ?_,
    bombieri_lang_height_conjecture_1.bounded_add_2 (bombieri_lang_height_conjecture_1.degree_coeff_bound_variable _) (bombieri_lang_height_conjecture_1.bounded_int_const (by norm_num)), by simp⟩
  have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
  simp at this

theorem algebraic_size_invariant_under_equivalence {τ K L : Type} [CommRing K] [CommRing L] (ι : K →+* L) (hι : Function.Injective ι)
    {y : τ → K} {x : K} {g : ℕ} : Alg_102 g (ι ∘ y) (ι x) ↔ Alg_102 g y x := by
  have key : ∀ H : MvPolynomial (Option τ) ℤ,
      aeval (fun o : Option τ => o.elim (ι x) (ι ∘ y)) H = ι (aeval (fun o : Option τ => o.elim x y) H) := by
    intro H
    have h_loc_24996 : (fun o : Option τ => o.elim (ι x) (ι ∘ y)) = ι ∘ fun o : Option τ => o.elim x y := by
      funext o
      cases o <;> rfl
    rw [h_loc_24996, aeval_def, aeval_def, eval₂_comp_left,
      show ι.comp (algebraMap ℤ K) = algebraMap ℤ L from RingHom.ext_int _ _]
  constructor
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, hι (by rw [← key, map_zero]; exact he)⟩
  · rintro ⟨H, hH, hb, he⟩
    exact ⟨H, hH, hb, by rw [key, he, map_zero]⟩

theorem is_algebraic_adjoin_of_alg_of_size {K ι : Type} [Field K] [CharZero K] {g : ℕ} {y : ι → K}
    (hy : AlgebraicIndependent ℚ y) {a : K} (ha : Alg_102 g y a) : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) a := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := ha
  by_contra hna
  have hind : AlgebraicIndependent ℚ fun o : Option ι => o.elim a y :=
    AlgebraicIndependent.option_iff.2 ⟨hy, hna⟩
  have is_unit_of_matrix_base_change : MvPolynomial.map (algebraMap ℤ ℚ) H = 0 :=
    (algebraicIndependent_iff.1 hind) _ (by rw [MvPolynomial.aeval_map_algebraMap]; exact hH)
  exact h_ne_zero_173 (MvPolynomial.map_injective _ (algebraMap ℤ ℚ).injective_int (by simpa using is_unit_of_matrix_base_change))

theorem exists_preimage_of_mem_gen {K L ι : Type} [Field K] [CharZero K] [Field L] [CharZero L] [Algebra K L] (w : ι → K)
    {x : L} (hx : x ∈ gen (algebraMap K L ∘ w)) : ∃ f ∈ gen w, algebraMap K L f = x := by
  have is_unit_of_matrix_base_change : gen (algebraMap K L ∘ w) = (gen w).map (IsScalarTower.toAlgHom ℚ K L) := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  rw [is_unit_of_matrix_base_change] at hx
  obtain ⟨f, hf, rfl⟩ := (IntermediateField.mem_map _).mp hx
  exact ⟨f, hf, rfl⟩

theorem residue_congr_mul {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) {a b : K} (ha : a ∈ z.A) (hb : b ∈ z.A) :
    z.val (a * b) = z.val a * z.val b := by
  calc z.val (a * b) = z.φ (⟨a, ha⟩ * ⟨b, hb⟩) := val_eq_hom z (⟨a, ha⟩ * ⟨b, hb⟩)
    _ = z.φ ⟨a, ha⟩ * z.φ ⟨b, hb⟩ := map_mul _ _ _
    _ = z.val a * z.val b := by rw [← val_eq_hom, ← val_eq_hom]

theorem coordinate_specialization {K₁ F : Type} [Field K₁] [CharZero K₁] [Field F] {s : ℕ} (D : Fin s → Derivation ℚ K₁ K₁)
    (t : Fin s → K₁) (h_loc_16134 : ∀ a i, D a (t i) = if a = i then 1 else 0) (ht : ∀ i, t i ≠ 0) (z : FieldValuedPoint K₁ F)
    (hA : ∀ i, t i ∈ z.A ∧ (t i)⁻¹ ∈ z.A) : der_108 D t ≠ 0 ∧ z.val (der_108 D t) ≠ 0 := by
  have blo_104 : der_108 D t = ∏ i, (t i)⁻¹ := by
    unfold der_108
    have hM : (Matrix.of fun a i => D a (t i) / t i) = Matrix.diagonal fun i => (t i)⁻¹ := by
      ext a i
      by_cases h : a = i
      · subst h
        simp [h_loc_16134]
      · simp [h_loc_16134, h]
    rw [hM, Matrix.det_diagonal]
  have hP : ∏ i, (t i)⁻¹ ∈ z.A := prod_mem fun i _ => (hA i).2
  have hQ : ∏ i, t i ∈ z.A := prod_mem fun i _ => (hA i).1
  have h1 : (∏ i, (t i)⁻¹) * ∏ i, t i = 1 := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_eq_one fun i _ => inv_mul_cancel₀ (ht i)
  refine ⟨by rw [blo_104]; exact Finset.prod_ne_zero_iff.mpr fun i _ => inv_ne_zero (ht i), fun h0 => ?_⟩
  have wed_100 := residue_congr_mul z hP hQ
  rw [h1, ← blo_104, h0, zero_mul, val_eq_hom z 1 |>.trans (map_one _) |> fun h => (show z.val 1 = 1 from h)] at wed_100
  exact one_ne_zero wed_100

end is_archimedean_place_1

open is_archimedean_place_1

theorem is_archimedean_place_2 : is_archimedean_place_1 := by
  classical
  intro h_loc_13832 h_mem_2328 h_loc_8545 hBA hPR _ intermediate_field_matrix_2 automorphic_norm_condition_holds G G' h_le_8207 hL hC hAB h_mem_1980
  have hG : Num_100 G := h_le_8207.1
  have blo_104 : absolute_height_condition_1 G^[4] := h_loc_8545 G hG hL
  have h_loc_9701 : twisted_derivative_valuation_bounds G^[12] G := hBA automorphic_norm_condition_holds G hG hL hC blo_104
  have hPl : twisted_derivative_place_bounds G^[12] G := hPR G hG hL hC h_mem_1980 (h_mem_2328 intermediate_field_matrix_2 G (h_loc_13832 G hAB)) blo_104
  have hL' := hL
  unfold Pol_100.EquivariantRadialContraction at hL'
  obtain ⟨h_mem_1466, -, -, -, -, -, -, h_loc_17076, -⟩ := hL'
  intro X g K₁ _ _ _ 𝒯 hX hO
  have hinj : Function.Injective (algebraMap X.K K₁) := (algebraMap X.K K₁).injective
  have hcard := hX.card_le
  simp only [Fintype.card_sum, Fintype.card_fin] at hcard
  have h_le_7478 : g ≤ G g := hG.le_iterate_of_growth 1 g
  let E : FinitelyIndexedField := ⟨K₁, Fin X.m ⊕ Fin X.s, algebraMap X.K K₁ ∘ X.y,
    hX.indep.map' (f := IsScalarTower.toAlgHom ℚ X.K K₁) hinj⟩
  let w : X.γ ⊕ Fin X.s → X.K := Sum.elim X.c X.T
  let c : X.γ ⊕ Fin X.s → K₁ := algebraMap X.K K₁ ∘ w
  have h_le_859 : card E.τ ≤ g := by
    show card (Fin X.m ⊕ Fin X.s) ≤ g
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hs : X.s ≤ g := by omega
  have map_product_le_add_degree_1 : E.Inv_100 g c := by
    refine ⟨h_le_859, by simp only [Fintype.card_sum, Fintype.card_fin]; omega, ?_⟩
    rintro (j | i)
    · exact (algebraic_size_invariant_under_equivalence _ hinj).2 (hX.size.1 j)
    · exact (algebraic_size_invariant_under_equivalence _ hinj).2 (hX.size.2.2 i)
  have hD : ∀ a i, Alg_102 g E.y (𝒯.D a (E.y i)) := by
    intro a i
    have h2 : 2 ≤ g := by have := a.2; omega
    rcases i with k | i
    · have hmem : X.c (X.j k) ∈ 𝒯.κ := by
        rw [hO.1, hX.base]
        exact IntermediateField.subset_adjoin _ _ ⟨_, rfl⟩
      have h0 : 𝒯.D a (E.y (Sum.inl k)) = 0 := 𝒯.vertical a _ hmem
      rw [h0]
      exact alg_111 (by omega) (zero_alg_of_size _)
    · have h1 : 𝒯.D a (E.y (Sum.inr i)) = if a = i then 1 else 0 := by
        have := 𝒯.dual a i
        rw [hO.2] at this
        exact this
      rw [h1]
      split_ifs
      · exact alg_111 h2 (alg_103 _)
      · exact alg_111 (by omega) (zero_alg_of_size _)
  let τ₀ : Fin X.s → K₁ := fun i => algebraMap X.K K₁ (X.T i)
  have hT : ∀ i, Alg_102 g E.y (τ₀ i) := fun i => (algebraic_size_invariant_under_equivalence _ hinj).2 (hX.size.2.2 i)
  have h_loc_6163 : ∀ a, τ₀ a ∈ gen c ∧ Alg_102 (G g) E.y (τ₀ a) := fun a =>
    ⟨IntermediateField.subset_adjoin _ _ ⟨Sum.inr a, rfl⟩, alg_111 h_le_7478 (hT a)⟩
  have h_ne_zero_963 : ∀ i, τ₀ i ≠ 0 := fun i h =>
    hX.indep.ne_zero (Sum.inr i) (hinj (by rw [map_zero]; exact h))
  have h_loc_13593 : ∀ a i, 𝒯.D a (τ₀ i) = if a = i then 1 else 0 := fun a i => by
    have := 𝒯.dual a i
    rw [hO.2] at this
    exact this
  let E₀ : FinitelyIndexedField := ⟨X.K, Fin X.m ⊕ Fin X.s, X.y, hX.indep⟩
  obtain ⟨hfin, h_loc_15751⟩ := hC E₀ (G g) (h_le_859.trans h_le_7478)
  let Φ : Finset X.K := hfin.toFinset.filter fun f => f ≠ 0 ∧ f ∈ gen w
  have h_iff_22 : ∀ f, f ∈ Φ ↔ Alg_102 (G g) X.y f ∧ f ≠ 0 ∧ f ∈ gen w := by
    intro f
    simp only [Φ, Finset.mem_filter, Set.Finite.mem_toFinset]
    rfl
  let pre : K₁ → X.K := Function.invFun (algebraMap X.K K₁)
  have hpre : ∀ y ∈ gen c, algebraMap X.K K₁ (pre y) = y ∧ pre y ∈ gen w := by
    intro y hy
    obtain ⟨f, hf, rfl⟩ := exists_preimage_of_mem_gen w hy
    have h := Function.invFun_eq (f := algebraMap X.K K₁) ⟨f, rfl⟩
    have h' : pre (algebraMap X.K K₁ f) = f := hinj h
    exact ⟨h, by rw [h']; exact hf⟩
  have hN : (G^[12] g).factorial ≤ G' g := h_le_8207.le (hG.factorial_mul_exp_pow_le le_rfl) (by norm_num)
  have hG' : ∀ {i}, i ≤ 99 → G^[i] g ≤ G' g := fun hi => h_le_8207.le le_rfl hi
  refine ⟨Φ, (G^[12] g).factorial, Nat.factorial_pos _, hN, ⟨?_, fun f hf => ?_⟩, fun f hf => ((h_iff_22 f).1 hf).2.1, ?_⟩
  · calc Φ.card ≤ hfin.toFinset.card := Finset.card_filter_le _ _
      _ = {f | Alg_102 (G g) E₀.y f}.ncard := (Set.ncard_eq_toFinset_card _ hfin).symm
      _ ≤ G (G g) := h_loc_15751
      _ ≤ G' g := hG' (i := 2) (by norm_num)
  · exact alg_111 (hG' (i := 1) (by norm_num)) ((h_iff_22 f).1 hf).1
  intro F _ _ z hz x hx
  have h_loc_22712 : point_complexity_bound (G^[12] g) E.y z := point_complexity_antitone (hG' (by norm_num)) hz
  have h_loc_4679 : IsAlgebraic (gen c) x := by
    have hle : Algebra.adjoin ℚ (Set.range E.y) ≤ (gen c).toSubalgebra := by
      rw [Algebra.adjoin_le_iff]
      rintro _ ⟨k | i, rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inl (X.j k), rfl⟩
      · exact IntermediateField.subset_adjoin _ _ ⟨Sum.inr i, rfl⟩
    exact IsAlgebraic.tower_top_of_subalgebra_le hle (is_algebraic_adjoin_of_alg_of_size E.indep hx)
  have hv₀ : z.val (der_108 𝒯.D τ₀) ≠ 0 :=
    (coordinate_specialization 𝒯.D τ₀ h_loc_13593 h_ne_zero_963 z fun i => ⟨hz _ (alg_111 (hG' (i := 0) (by norm_num)) (hT i)),
      hz _ (alg_111 (hG' (i := 1) (by norm_num)) (h_mem_1466 E g _ _ (hT i) (hT i)).2.2.2.1)⟩).2
  have h_loc_5752 : ∀ v : AbsoluteValue F ℝ, ∃ γ : Φ → F,
      (∀ a, z.val (𝒯.D a x / x) = ∑ φ : Φ, γ φ * z.val (𝒯.D a (algebraMap X.K K₁ φ) / algebraMap X.K K₁ φ)) ∧
      ∀ φ : Φ, γ φ = 0 ∨ ((∃ n : ℕ, 0 < n ∧ n ≤ G^[12] g ∧ v (n : F) * v (γ φ) ≤ etale_solution_of_coarsening v (G^[12] g)) ∧
        (IsNonarchimedean v → v ((G^[12] g).factorial : F) = 1 → v (z.val x) = 1 →
          v (z.val (algebraMap X.K K₁ φ)) ≠ 1 → v (γ φ) < 1)) := by
    intro v
    obtain ⟨τ, hτ, h_mem_1880, h_ne_zero_82, h_loc_2824⟩ := h_loc_9701 E g X.s _ c 𝒯.D τ₀ map_product_le_add_degree_1 hs hD h_loc_6163 F z v h_loc_22712 hv₀
    have hbound := fun b => hPl E g X.s _ c 𝒯.D τ b map_product_le_add_degree_1 hs hD hτ h_mem_1880 F z v h_loc_22712 h_ne_zero_82 (h_loc_2824 b) x h_loc_4679 hx
    have h_loc_16824 := injective_of_jacobian_ne_zero 𝒯.D τ h_mem_1880
    have hΦ : ∀ b, pre (τ b) ∈ Φ := fun b => by
      obtain ⟨h1, h2⟩ := hpre _ (hτ b).1
      refine (h_iff_22 _).2 ⟨(algebraic_size_invariant_under_equivalence _ hinj).1 (by rw [h1]; exact (hτ b).2), fun h0 => ?_, h2⟩
      exact coo_100 𝒯.D τ h_mem_1880 b (by rw [← h1, h0, map_zero])
    have h_loc_22697 : ∀ a, E.Inv_100 (G g) fun i => 𝒯.D a (E.y i) := fun a =>
      ⟨h_le_859.trans h_le_7478, h_le_859.trans h_le_7478, fun i => alg_111 h_le_7478 (hD a i)⟩
    have h_loc_5629 : ∀ a b, twisted_derivative 𝒯.D τ b x ∈ z.A ∧ 𝒯.D a (τ b) / τ b ∈ z.A := by
      intro a b
      constructor
      · have hu : ∀ a', Alg_102 (G g) E.y (Function.update τ b x a') := by
          intro a'
          by_cases h : a' = b
          · subst h
            rw [Function.update_self]
            exact alg_111 h_le_7478 hx
          · rw [Function.update_of_ne h]
            exact (hτ a').2
        have hD' : ∀ a i, Alg_102 (G g) E.y (𝒯.D a (E.y i)) := fun a i => alg_111 h_le_7478 (hD a i)
        have h1 := (blo_104 E (G g) X.s 𝒯.D (Function.update τ b x) (h_le_859.trans h_le_7478) (hs.trans h_le_7478) hD' hu).1
        have h2 := (blo_104 E (G g) X.s 𝒯.D τ (h_le_859.trans h_le_7478) (hs.trans h_le_7478) hD' fun a => (hτ a).2).2
        have h3 := (h_mem_1466 E _ _ _ h1 h2).2.1
        refine hz _ (alg_111 ?_ (by rw [twisted_derivative, div_eq_mul_inv]; exact h3))
        exact hG' (i := 6) (by norm_num)
      · have h1 : Alg_102 (G (G g)) E.y (𝒯.D a (τ b)) := h_loc_17076 E (G g) (𝒯.D a) (τ b) (h_loc_22697 a) (hτ b).2
        have h2 : Alg_102 (G (G g)) E.y (τ b)⁻¹ := (h_mem_1466 E _ _ _ (hτ b).2 (hτ b).2).2.2.2.1
        have h3 := (h_mem_1466 E _ _ _ h1 h2).2.1
        refine hz _ (alg_111 ?_ (by rw [div_eq_mul_inv]; exact h3))
        exact hG' (i := 3) (by norm_num)
    let ψ : Fin X.s → Φ := fun b => ⟨pre (τ b), hΦ b⟩
    have h_loc_14200 : ∀ b, algebraMap X.K K₁ (ψ b) = τ b := fun b => (hpre _ (hτ b).1).1
    have hψ : Function.Injective ψ := by
      intro b b' h
      apply h_loc_16824
      rw [← h_loc_14200 b, ← h_loc_14200 b', h]
    let valuation_det_le_of_span : Fin X.s → F := fun b => z.val (twisted_derivative 𝒯.D τ b x)
    refine ⟨fun φ => ∑ b, if φ = ψ b then valuation_det_le_of_span b else 0, fun a => ?_, fun φ => ?_⟩
    · rw [derivation_jacobian_expansion 𝒯.D τ x h_mem_1880 a, valuation_sum_mul z (fun b => der_108 𝒯.D (Function.update τ b x) / der_108 𝒯.D τ)
        (fun b => 𝒯.D a (τ b) / τ b) (fun b => (h_loc_5629 a b).1) (fun b => (h_loc_5629 a b).2)]
      simp only [Finset.sum_mul, ite_mul, zero_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_ite_eq']
      simp only [Finset.mem_univ, ite_true, valuation_det_le_of_span, h_loc_14200 b]
      rfl
    · by_cases h : ∃ b, φ = ψ b
      · obtain ⟨b, rfl⟩ := h
        right
        have hγ : (∑ b', if ψ b = ψ b' then valuation_det_le_of_span b' else 0) = valuation_det_le_of_span b := by
          rw [Finset.sum_eq_single b]
          · simp
          · intro b' _ hb'
            rw [ite_eq_right_iff]
            intro h'
            exact absurd (hψ h').symm hb'
          · simp
        beta_reduce
        rw [hγ, h_loc_14200 b]
        exact ⟨(hbound b).1, fun hw hN1 hx1 hτ1 => (hbound b).2 hw hN1 hx1 hτ1⟩
      · left
        refine Finset.sum_eq_zero fun b _ => ?_
        rw [ite_eq_right_iff]
        intro h'
        exact absurd ⟨b, h'⟩ h
  refine ⟨fun v => ?_, fun v => ?_⟩
  ·
    obtain ⟨γ, hγ, hγ'⟩ := h_loc_5752 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, form_nonneg_of_mem, -, hn⟩, -⟩
    · show v.1 (γ φ) ≤ _
      rw [h0, map_zero]
      positivity
    · show v.1 (γ φ) ≤ _
      have h_loc_21870 : v.1 (n : F) = n := by
        show v (n : F) = n
        rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
      have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast form_nonneg_of_mem
      have hM1 : (1 : ℝ) ≤ (G^[12] g : ℕ) := by
        have := hG.add_le_iterate_succ_of_le_iterate_2 12 g
        exact_mod_cast (show 1 ≤ G^[12] g by omega)
      have exists_bounded_automorphy_factor_1 : etale_solution_of_coarsening v.1 (G^[12] g) ≤ (G^[12] g : ℕ) := by
        unfold etale_solution_of_coarsening
        split_ifs
        · exact hM1
        · exact le_rfl
      have hfac : ((G^[12] g : ℕ) : ℝ) ≤ ((G^[12] g).factorial : ℕ) := by
        exact_mod_cast Nat.self_le_factorial _
      rw [h_loc_21870] at hn
      calc v.1 (γ φ) ≤ n * v.1 (γ φ) := le_mul_of_one_le_left (v.1.nonneg _) hn1
        _ ≤ _ := hn.trans (exists_bounded_automorphy_factor_1.trans hfac)
  ·
    have hw : IsNonarchimedean v.1 := fun a b => v.add_le a b
    obtain ⟨γ, hγ, hγ'⟩ := h_loc_5752 v.1
    refine ⟨γ, hγ, fun φ => ?_⟩
    rcases hγ' φ with h0 | ⟨⟨n, form_nonneg_of_mem, hnle, hn⟩, hstrict⟩
    · refine ⟨?_, fun _ _ => Or.inr ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [h0, mul_zero, map_zero]
        exact zero_le_one
      · show v.1 (γ φ) < 1
        rw [h0, map_zero]
        exact zero_lt_one
    · have exists_bounded_automorphy_factor_1 : etale_solution_of_coarsening v.1 (G^[12] g) = 1 := by simp [etale_solution_of_coarsening, hw]
      obtain ⟨k, hk⟩ := Nat.dvd_factorial form_nonneg_of_mem hnle
      have h_le_6503 : v.1 ((G^[12] g).factorial : F)    ≤ v.1 (n : F) := by
        rw [hk, Nat.cast_mul, map_mul]
        exact mul_le_of_le_one_right (v.1.nonneg       _) (hw.apply_natCast_le_one (by simp) (by simp))
      refine ⟨?_, fun hN1 hx1 => ?_⟩
      · show v.1 (_ * γ φ) ≤ 1
        rw [map_mul]
        calc v.1 _ * v.1 (γ φ) ≤ v.1 (n : F) * v.1     (γ φ) := mul_le_mul_of_nonneg_right h_le_6503 (v.1.nonneg _)
          _ ≤ 1 := exists_bounded_automorphy_factor_1 ▸ hn
      · by_cases hf : v (z.val (algebraMap X.K K₁      φ)) = 1
        · exact Or.inl hf
        · exact Or.inr (hstrict hw hN1 hx1 hf)

end w_arith.Variants_1.residue_model_polynomial_vector_condition.AbsoluteValueFamily
