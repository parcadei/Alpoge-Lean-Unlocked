module
public import P.FiniteSetLogBound_M32997
public import P.FiniteDerivationApply_M00417
public import P.Jump_M35996

@[expose] public section

noncomputable section

namespace w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_condition
open AbcStatement_1 MvPolynomial Matrix w_arith.V.EffectiveForm_1 w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.Moc_101 w_arith.V.weighted_order_bound.Moc_101.NumberFieldExtensions
open Fintype (card)

section Values
variable {K : Type} [Field K] (z : FieldValuedPoint K ℚ)

theorem val_eq_hom_of_mem {x : K} (hx : x ∈ z.A) : z.val x = z.φ ⟨x, hx⟩ := by
  simp [FieldValuedPoint.val, hx]

theorem has_value_at_add {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x + y) = z.val x + z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (add_mem hx hy), ← map_add]
  rfl

theorem residue_congr_mul {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x * y) = z.val x * z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (mul_mem hx hy), ← map_mul]
  rfl

theorem val_sub_1 {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) : z.val (x - y) = z.val x - z.val y := by
  rw [val_eq_hom_of_mem z hx, val_eq_hom_of_mem z hy, val_eq_hom_of_mem z (sub_mem hx hy), ← map_sub]
  rfl

theorem val_int_cast (k : ℤ) : z.val (k : K) = k := by
  rw [val_eq_hom_of_mem z (intCast_mem _ k)]
  have h : (⟨(k : K), intCast_mem _ k⟩ : z.A) = (k : z.A) := Subtype.ext (by simp)
  rw [h, map_intCast]

theorem place_val_zero : z.val (0 : K) = 0 := by simpa using val_int_cast z 0

theorem val_100 : z.val (1 : K) = 1 := by simpa using val_int_cast z 1

theorem map_inv_of_mem (hl : ChartedDeformationData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) :
    x⁻¹ ∈ z.A ∧ z.val x⁻¹ = (z.val x)⁻¹ := by
  have hi := hl x hx h
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact h (place_val_zero z)
  refine ⟨hi, eq_inv_of_mul_eq_one_right ?_⟩
  rw [← residue_congr_mul z hx hi, mul_inv_cancel₀ hx0, val_100]

theorem val_aeval_div (hl : ChartedDeformationData z) {x y : K} (hx : x ∈ z.A) (hy : y ∈ z.A) (h : z.val y ≠ 0) :
    x / y ∈ z.A ∧ z.val (x / y) = z.val x / z.val y := by
  obtain ⟨hi, wed_100⟩ := map_inv_of_mem z hl hy h
  rw [div_eq_mul_inv, div_eq_mul_inv, ← wed_100]
  exact ⟨mul_mem hx hi, residue_congr_mul z hx hi⟩

theorem zpow_mem_and_val (hl : ChartedDeformationData z) {x : K} (hx : x ∈ z.A) (h : z.val x ≠ 0) (k : ℤ) :
    x ^ k ∈ z.A ∧ z.val (x ^ k) = z.val x ^ k := by
  have ten_101 : ∀ n : ℕ, x ^ n ∈ z.A ∧ z.val (x ^ n) = z.val x ^ n := by
    intro n
    induction n with
    | zero => exact ⟨by simp, by simpa using val_100 z⟩
    | succ n ih => exact ⟨by simpa [pow_succ] using mul_mem ih.1 hx,
          by rw [pow_succ, residue_congr_mul z ih.1 hx, ih.2, pow_succ]⟩
  rcases Int.eq_nat_or_neg k with ⟨n, rfl | rfl⟩
  · simpa using ten_101 n
  · have hn : z.val (x ^ n) ≠ 0 := by rw [(ten_101 n).2]; exact pow_ne_zero n h
    obtain ⟨hi, wed_100⟩ := map_inv_of_mem z hl (ten_101 n).1 hn
    rw [_root_.zpow_neg, zpow_natCast, _root_.zpow_neg, zpow_natCast, ← (ten_101 n).2]
    exact ⟨hi, wed_100⟩

end Values

section CommonModulusApproximation_1
variable {G : ℕ → ℕ}

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : Alg_102 g y x)
    (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨P, hP, hb, he⟩ := h
  exact ⟨P, hP, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

theorem polynomial_size_bounds_mono_2 {X : AnalyticLocalSection} {g g' : ℕ} (h : X.Pol_100 g) (hg : g ≤ g') : X.Pol_100 g' :=
  ⟨h.indep, h.base, h.top, h.card_le.trans hg, fun j => alg_111 (h.size.1 j) hg,
    fun l => alg_111 (h.size.2.1 l) hg, fun i => alg_111 (h.size.2.2 i) hg⟩

def reconstruction_field (X : AnalyticLocalSection) (h : AlgebraicIndependent ℚ X.y) : FinitelyIndexedField :=
  { K := X.K, τ := Fin X.m ⊕ Fin X.s, y := X.y, indep := h }

theorem alg_of_size_int_cast (sz : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection} {g : ℕ} (hX : X.Pol_100 g) {x : X.K} (hx : Alg_102 g X.y x)
    (m : ℤ) (hm : m.natAbs ≤ 2 ^ g) : Alg_102 (G g) X.y (m : X.K) :=
  (sz.1 (reconstruction_field X hX.indep) g x x hx hx).2.2.2.2.2 m hm

theorem alg_of_size_div (sz : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {X : AnalyticLocalSection} {g : ℕ} (hX : X.Pol_100 g) {a b : X.K}
    (ha : Alg_102 g X.y a) (hb : Alg_102 g X.y b) : Alg_102 (G (G g)) X.y (a / b) := by
  have hi := (sz.1 (reconstruction_field X hX.indep) g b b hb hb).2.2.2.1
  have ha' := alg_111 ha (hG.weight_lt_of_boundary_bound g).le
  rw [div_eq_mul_inv]
  exact (sz.1 (reconstruction_field X (hX.indep)) (G g) a b⁻¹ ha' hi).2.1

theorem algebraic_size_one_add (sz : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {X : AnalyticLocalSection} {g : ℕ} (hX : X.Pol_100 g) {a : X.K}
    (ha : Alg_102 g X.y a) : Alg_102 (G (G g)) X.y (1 + a) := by
  have h1 := alg_of_size_int_cast sz hX ha 1 (by simpa using Nat.one_le_two_pow)
  have ha' := alg_111 ha (hG.weight_lt_of_boundary_bound g).le
  have h := (sz.1 (reconstruction_field X hX.indep) (G g) _ a h1 ha').1
  rw [Int.cast_one] at h
  exact h

theorem algebraic_size_derivation_bound (sz : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {X : AnalyticLocalSection} {g : ℕ} (hX : X.Pol_100 g) (a : Fin X.s) {x : X.K}
    (hx : Alg_102 g X.y x) : Alg_102 (G (G g)) X.y (X.D a x) := by
  have hcard : card (Fin X.m ⊕ Fin X.s) ≤ g := by
    have := hX.card_le
    omega
  have h_le_7478 := (hG.weight_lt_of_boundary_bound g).le
  refine (sz.2.2.2.2.2.2.2.1 (reconstruction_field X hX.indep) (G g) (X.D a) x ⟨hcard.trans h_le_7478, hcard.trans h_le_7478, fun i => ?_⟩
    (alg_111 hx h_le_7478))
  rcases i with k | t
  · have hc : X.c (X.j k) ∈ X.κ := by
      rw [hX.base]
      exact IntermediateField.subset_adjoin _ _ ⟨X.j k, rfl⟩
    have h0 : X.D a (X.y (.inl k)) = ((0 : ℤ) : X.K) := by
      simpa [AnalyticLocalSection.y] using X.vertical a _ hc
    show Alg_102 (G g) X.y (X.D a (X.y (.inl k)))
    rw [h0]
    exact alg_of_size_int_cast sz hX hx 0 (by simp)
  · have h1 : X.D a (X.y (.inr t)) = ((if a = t then 1 else 0 : ℤ) : X.K) := by
      simp only [AnalyticLocalSection.y, Sum.elim_inr, X.dual]
      split_ifs <;> simp
    show Alg_102 (G g) X.y (X.D a (X.y (.inr t)))
    rw [h1]
    exact alg_of_size_int_cast sz hX hx _ (by split_ifs <;> simp [Nat.one_le_two_pow])

theorem sized_family_estimate (sz : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) {X : AnalyticLocalSection} {g : ℕ} (hX : X.Pol_100 g) (a : Fin X.s) {x : X.K}
    (hx : Alg_102 g X.y x) : Alg_102 (G^[4] g) X.y (X.D a x / x) :=
  alg_of_size_div sz hG (polynomial_size_bounds_mono_2 hX ((hG.weight_lt_of_boundary_bound g).le.trans (hG.weight_lt_of_boundary_bound (G g)).le)) (algebraic_size_derivation_bound sz hG hX a hx)
    (alg_111 hx ((hG.weight_lt_of_boundary_bound g).le.trans (hG.weight_lt_of_boundary_bound (G g)).le))

theorem bounded_prod_var_pow {σ : Type} {g : ℕ} (s : σ →₀ ℕ) (hs : (monomial s (1 : ℤ)).totalDegree ≤ g) :
    Bounded_1 g (monomial s (1 : ℤ)) :=
  ⟨hs, by
    classical
    simp [support_monomial, coeff_monomial, Nat.one_le_two_pow]⟩

theorem alg_of_size_div_zpow (sz : Pol_100.EquivariantRadialContraction G) {X : AnalyticLocalSection} {g : ℕ} (hX : X.Pol_100 g) {f y : X.K} (hf : Alg_102 g X.y f)
    (hy : Alg_102 g X.y y) (hy0 : y ≠ 0) (k : ℤ) (hk : k.natAbs + 1 ≤ g) : Alg_102 (G g) X.y (f / y ^ k) := by
  have hq : Quo_100 g ![f, y] (f / y ^ k) := by
    refine ⟨MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat, MvPolynomial.X 1 ^ k.toNat, ?_, ?_,
      ?_, ?_⟩
    · rw [X_pow_eq_monomial, MvPolynomial.X, monomial_mul_monomial, one_mul]
      refine bounded_prod_var_pow _ ?_
      rw [← one_mul (1 : ℤ), ← monomial_mul_monomial, ← MvPolynomial.X, ← X_pow_eq_monomial]
      refine (totalDegree_mul _ _).trans ?_
      rw [totalDegree_X, totalDegree_X_pow]
      omega
    · rw [X_pow_eq_monomial]
      refine bounded_prod_var_pow _ ?_
      rw [← X_pow_eq_monomial, totalDegree_X_pow]
      omega
    · show aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat) ≠ 0
      rw [map_pow, aeval_X]
      exact pow_ne_zero _ hy0
    · have hk' : y ^ k = y ^ k.toNat / y ^ (-k).toNat := by
        rw [← zpow_natCast, ← zpow_natCast, ← zpow_sub₀ hy0]
        congr 1
        omega
      have he : aeval ![f, y] (MvPolynomial.X 1 ^ k.toNat : MvPolynomial (Fin 2) ℤ) * (f / y ^ k) =
          aeval ![f, y] (MvPolynomial.X 0 * MvPolynomial.X 1 ^ (-k).toNat : MvPolynomial (Fin 2) ℤ) := by
        rw [map_mul, map_pow, map_pow, aeval_X, aeval_X]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
        rw [hk']
        field_simp
      exact he
  exact (sz.2.1 (reconstruction_field X hX.indep) g (Fin 2)).1 ![f, y] _ (Fin.forall_fin_two.2 ⟨hf, hy⟩) hq

end CommonModulusApproximation_1

section ObservableFiltrationHypotheses

def exists_alg_closed_valuation_extension {s s' : ℕ} (e : Fin s ↪ Fin s') : Matrix (Fin s') (Fin s) ℚ := Matrix.of fun b a => if b = e a then 1 else 0

theorem transpose_mul_equiv_matrix {s s' : ℕ} (e : Fin s ↪ Fin s') : (exists_alg_closed_valuation_extension e)ᵀ * exists_alg_closed_valuation_extension e = 1 := by
  ext a c
  simp [exists_alg_closed_valuation_extension, Matrix.mul_apply, Matrix.one_apply, e.injective.eq_iff]
  split_ifs <;> simp_all

theorem row_map_eq_mul_vec (ext : FieldExtensionData.absolute_value_valuation_condition_1) {X X' : AnalyticLocalSection} (ε : X.GermEmbedding X') (f : X.K)
    (hf : ∀ a, X.D a f / f ∈ X.z.A) : X'.row X'.D (ε.j f) = exists_alg_closed_valuation_extension ε.e *ᵥ X.row X.D f := by
  funext b
  have chain := transcendence_basis_derivation_bound ext X.κ X'.κ X.T X.basis X.D X.vertical X.dual ε.j ε.const (X'.D b) (X'.vertical b) f
  simp only [← ε.coord, X'.dual] at chain
  simp only [AnalyticLocalSection.row, mulVec, dotProduct, exists_alg_closed_valuation_extension, Matrix.of_apply]
  by_cases hb : ∃ a, b = ε.e a
  · obtain ⟨a, rfl⟩ := hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if ε.e a = ε.e a' then (1 : M) else 0) * v a' = v a :=
      fun v => by simp [ε.e.injective.eq_iff]
    rw [hs, chain, hs, ← map_div₀, (ε.val _ (hf a)).2]
  · simp only [not_exists] at hb
    have hs : ∀ {M : Type} [Semiring M] (v : Fin X.s → M), ∑ a', (if b = ε.e a' then (1 : M) else 0) * v a' = 0 :=
      fun v => Finset.sum_eq_zero fun a' _ => by simp [hb a']
    rw [hs, chain, hs, zero_div, place_val_zero]

theorem exists_descended_action {s s' : ℕ} (ι : Fin s ↪ Fin s') (e' : Matrix (Fin s') (Fin s') ℚ) (lie_bracket_eq_zero_of_ne : e'.det ≠ 0) :
    ∃ (e : Matrix (Fin s) (Fin s) ℚ) (σ : Fin s → Fin s'), e.det ≠ 0 ∧
      ∀ v : Fin s → ℚ, ∀ a, (e *ᵥ v) a = (e' *ᵥ (exists_alg_closed_valuation_extension ι *ᵥ v)) (σ a) := by
  obtain ⟨σ, hσ⟩ := exists_of_independent_powers_and_det (e' * exists_alg_closed_valuation_extension ι) ((exists_alg_closed_valuation_extension ι)ᵀ * e'⁻¹) (by
    rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul_cancel_left _ _ (isUnit_iff_ne_zero.2 lie_bracket_eq_zero_of_ne), transpose_mul_equiv_matrix])
  exact ⟨_, σ, hσ, fun v a => by rw [Matrix.mulVec_mulVec]; rfl⟩

end ObservableFiltrationHypotheses

section Bounds
variable {G G₁ H G' : ℕ → ℕ}

theorem iterate_le_section_bound (hA : PadicSectionData G G₁ H G') {i : ℕ} (hi : i ≤ 99) (b : ℕ) : G^[i] b ≤ G' b :=
  ((hA.1.1.iterate_le_size_add_mul hi le_rfl).trans ((hA.1.2 b).trans (hA.2.1 b))).trans
    (Lift.le hA.2.2 (i := 1) le_rfl (by norm_num))

theorem uni_113 (hA : PadicSectionData G G₁ H G') (g : ℕ) : 4 * g * (g + 1) * G g + 1 + 1 ≤ H^[7] g := by
  have hH := hA.2.2.1
  have hGH : G g ≤ H^[2] g := ((hA.1.1.iterate_le_size_add_mul (i := 1) (j := 99) (by norm_num) le_rfl).trans
    ((hA.1.2 g).trans (hA.2.1 g))).trans (hH.iterate_le_size_add_mul (i := 1) (j := 2) (by norm_num) le_rfl)
  have h4 : 4 ≤ H^[2] g := (by norm_num : 4 ≤ 1000).trans (hH.thousand_le_majorant g)
  have hg1 : g + 1 ≤ H^[2] g := (hH.weight_lt_of_boundary_bound g).trans_le (hH.iterate_le_size_add_mul (i := 1) (j := 2) (by norm_num) le_rfl)
  have one : ∀ i, 1 ≤ i → 1 ≤ H^[i] g := fun i hi => le_trans (by omega) (hH.add_le_iterate_succ_of_le_iterate_2 i g)
  have a1 := hH.mat_101 h4 (hH.up (i := 0) (j := 2) le_rfl (by norm_num))
  have a2 := hH.mat_101 a1 (hH.up hg1 (by norm_num : 2 ≤ 3))
  have a3 := hH.mat_101 a2 (hH.up hGH (by norm_num : 2 ≤ 4))
  exact hH.lev_100 (hH.lev_100 a3 (one 5 (by norm_num))) (one 6 (by norm_num))

theorem period_series_relation (hG : Num_100 G) {c R b : ℕ} (hc : c ≤ b) (hR : R ≤ b) : 1 + c * (R + R + 1) ≤ G^[4] b := by
  have one : ∀ i, 1 ≤ i → 1 ≤ G^[i] b := fun i hi => le_trans (by omega) (hG.add_le_iterate_succ_of_le_iterate_2 i b)
  have a1 := hG.lev_100 (i := 0) hR hR
  have a2 := hG.lev_100 a1 (one 1 le_rfl)
  have a3 := hG.mat_101 (hG.up (i := 0) (j := 2) hc (by norm_num)) a2
  exact hG.lev_100 (one 3 (by norm_num)) a3

end Bounds

end w_arith.V.EffectiveHeightBounds.Moc_101.number_field_polynomial_log_condition

namespace w_arith.V.EffectiveHeightBounds.Moc_101
open AbcStatement_1 Matrix w_arith.V.EffectiveForm_1 w_arith.V.EffectiveForm_1.Field w_arith.V.weighted_order_bound w_arith.V.weighted_order_bound.Moc_101
open w_arith.V.weighted_order_bound.Moc_101.NumberFieldExtensions number_field_polynomial_log_condition

theorem polynomial_field_bound_2 : number_field_polynomial_condition_of_contraction := by
  intro mono ext _ level G G₁ H G' hA sz values free adj X E Φ g J hD hΦ h0
  classical
  have hG : Num_100 G := hA.1.1
  have hH : Num_100 H := hA.2.2.1
  have blo_104 : 0 ≤ J := by
    obtain ⟨g', -, hs, -⟩ := hD.2.2
    exact (Nat.cast_nonneg _).trans hs.1
  have h_loc_4101 : X.Wro_100 G (G g) J := mono G G' X g (G g) 1 J hG (hG.weight_lt_of_boundary_bound g).le le_rfl
        (fun b _ => iterate_le_section_bound hA (by norm_num) b) hD
  have h_loc_7209 : X.Wro_100 G (G^[4] g) J :=
    mono G G' X g (G^[4] g) 4 J hG (hG.le_iterate_of_growth 4 g) le_rfl (fun b _ => iterate_le_section_bound hA (by norm_num) b) hD
  have h_loc_22470 := (values X (G g) J).1 h_loc_4101
  have com_102 := (values X g J).2 ⟨hD.1, hD.2.1, h_loc_22470.2.2.1, h_loc_22470.2.2.2⟩
  have h_le_5470 : ∀ x, Alg_102 (G^[4] g) X.y x → x ∈ X.z.A := ((values X (G^[4] g) J).1 h_loc_7209).2.2.2
  have log_height_le_of_size_bound : ∀ f ∈ Φ, Alg_102 g X.y f := hΦ.2
  have h_mem_2435 : ∀ f ∈ Φ, f ∈ X.z.A := fun f hf => h_le_5470 f (alg_111 (log_height_le_of_size_bound f hf) (hG.le_iterate_of_growth 4 g))
  have h_mem_423 : ∀ f ∈ Φ, ∀ a, X.D a f / f ∈ X.z.A := fun f hf a => h_le_5470 _ (sized_family_estimate sz hG hD.1 a (log_height_le_of_size_bound f hf))
  have eva_108 : ∀ f : Φ, X.z.val f ≠ 0 := fun f => (com_102 f (log_height_le_of_size_bound f f.2)).1 (h0 f f.2)
  have h_loc_19600 : ∑ f : Φ, ht (X.z.val f) ≤ g * G g * J := by
    calc ∑ f : Φ, ht (X.z.val f) ≤ ∑ _f : Φ, (G g * J : ℝ) := Finset.sum_le_sum fun f _ => (com_102 f (log_height_le_of_size_bound f f.2)).2.1
      _ = Φ.card * (G g * J) := by simp
      _ ≤ g * (G g * J) :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hΦ.1) (mul_nonneg (Nat.cast_nonneg _) blo_104)
      _ = g * G g * J := by ring
  obtain ⟨u, B, hu, hB⟩ := exceptional_prime_height_bounds (4 * g * (g + 1) * G g + 1) fun f : Φ => X.z.val f
  obtain ⟨h_loc_5751, h_arg_12328, hlo_168⟩ := hB eva_108
  have submodule_independence : 2 * (g + 1) * paired_integrals_eq_diagonal B ≤ J := by
    have hm0 : 0 ≤ paired_integrals_eq_diagonal B := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
    have h1 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * paired_integrals_eq_diagonal B ≤ 2 * (g * G g * J) := h_arg_12328.trans (by linarith)
    push_cast at h1
    have h2 : ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * (2 * (g + 1) * paired_integrals_eq_diagonal B) ≤
        ((4 * g * (g + 1) * G g + 1 : ℕ) : ℝ) * J := by
      push_cast
      nlinarith [mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ 2 * (g + 1))]
    exact le_of_mul_le_mul_left h2 (by positivity)
  have h_loc_14013 := uni_113 hA g
  have h_ne_zero_374 : X.Wro_100 H (H^[7] g) J :=
    mono H G' X g (H^[7] g) 7 J hH (hH.le_iterate_of_growth 7 g) le_rfl (fun b _ => Lift.le hA.2.2 le_rfl (by norm_num)) hD
  have hut : ht ((u : ℕ) : ℚ) ≤ (H^[7] g : ℕ) * J := by
    rw [height_nat_cast_2 hu]
    have h2 : 2 * g * G g ≤ 4 * g * (g + 1) * G g := by nlinarith [Nat.zero_le (g * G g)]
    have h4 : 4 * g * (g + 1) * G g ≤ H^[7] g := by omega
    have h3 : ((2 * g * G g : ℕ) : ℝ) ≤ (H^[7] g : ℕ) := by exact_mod_cast h2.trans h4
    push_cast at h3
    nlinarith [mul_le_mul_of_nonneg_right h3 blo_104]
  obtain ⟨X', ε, g₂, ⟨a₀, hva, -⟩, h_le_1546, -, hD'⟩ :=
    adj X (H^[7] g) J Unit (fun _ => ((u : ℕ) : ℚ)) (by rw [Fintype.card_unit]; omega) (fun _ => hut) h_ne_zero_374
  have h_le_4981 : g ≤ g₂ := (hH.le_iterate_of_growth 7 g).trans h_le_1546
  have hX' : X'.Pol_100 g₂ := hD'.1
  have h_loc_2424 : Alg_102 g₂ X'.y (X'.w (a₀ ())) := hX'.size.2.1 _
  have hyv : X'.z.val (X'.w (a₀ ())) = u := hva ()
  have hu0 : ((u : ℕ) : ℚ) ≠ 0 := by exact_mod_cast hu.ne'
  have hy0 : X'.w (a₀ ()) ≠ 0 := fun h => by rw [h, place_val_zero] at hyv; exact hu0 hyv.symm
  have h_mem_567 : ∀ f ∈ Φ, Alg_102 g₂ X'.y (ε.j f) := fun f hf => alg_111 (ε.size g f (log_height_le_of_size_bound f hf)) h_le_4981
  set y := X'.w (a₀ ()) with hy
  set R := 4 * g * (g + 1) * G g + 1 with hR
  set S : Finset X'.K := insert (1 + y)
    ((Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R).image fun p : Φ × ℤ => ε.j p.1 / y ^ p.2) with hS
  have h_loc_15553 : subgroup_growth_condition (G^[6] g₂) X'.y S := by
    refine ⟨?_, fun x hx => ?_⟩
    · have hc : (Finset.univ ×ˢ Finset.Icc (-(R : ℤ)) R : Finset (Φ × ℤ)).card = Φ.card * (R + R + 1) := by
        rw [Finset.card_product, Finset.card_univ, Fintype.card_coe, Int.card_Icc]
        congr 1
        omega
      have h_loc_20465 := period_series_relation hG (hΦ.1.trans h_le_4981) (by omega : R ≤ g₂)
      calc S.card ≤ _ + 1 := Finset.card_insert_le _ _
        _ ≤ Φ.card * (R + R + 1) + 1 := by rw [← hc]; exact Nat.add_le_add_right Finset.card_image_le 1
        _ ≤ G^[4] g₂ := by omega
        _ ≤ G^[6] g₂ := hG.iterate_le_size_add_mul (by norm_num) le_rfl
    · rcases Finset.mem_insert.1 hx with rfl | hx
      · exact alg_111 (algebraic_size_one_add sz hG hX' h_loc_2424) (hG.iterate_le_size_add_mul (i := 2) (j := 6) (by norm_num) le_rfl)
      · obtain ⟨⟨f, k⟩, hk, rfl⟩ := Finset.mem_image.1 hx
        have hk' := Finset.mem_Icc.1 (Finset.mem_product.1 hk).2
        exact alg_111 (alg_of_size_div_zpow sz hX' (h_mem_567 f f.2) h_loc_2424 hy0 k (by omega))
          (hG.iterate_le_size_add_mul (i := 1) (j := 6) (by norm_num) le_rfl)
  have hg₃ : 4 * G^[6] g₂ + 2 ≤ G^[9] g₂ := by
    have h4 : 4 ≤ G^[7] g₂ := (by norm_num : 4 ≤ 1000).trans
      ((hG.thousand_le_majorant g₂).trans (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
    have a1 := hG.mat_101 h4 (hG.up (i := 6) (j := 7) le_rfl (by norm_num))
    exact hG.lev_100 a1 (le_trans (by norm_num) (hG.add_le_iterate_succ_of_le_iterate_2 8 g₂))
  have h_loc_10948 : X'.Wro_100 G (4 * G^[6] g₂ + 2) J := mono G G₁ X' g₂ _ 9 J hG
    ((hG.le_iterate_of_growth 6 g₂).trans (by omega)) hg₃ (fun b _ => (hG.iterate_le_size_add_mul (by norm_num) le_rfl).trans (hA.1.2 b)) hD'
  obtain ⟨Φ', h_loc_9611, hsub⟩ := level X' (G^[6] g₂) S (polynomial_size_bounds_mono_2 hX' (hG.le_iterate_of_growth 6 g₂)) h_loc_15553
  obtain ⟨e', lie_bracket_eq_zero_of_ne, h_loc_24452⟩ := free X' (E ∪ B) Φ' _ J trivial h_loc_10948 h_loc_9611
  have hA' : ∀ x, Alg_102 (4 * G^[6] g₂ + 2) X'.y x → x ∈ X'.z.A := ((values X' _ J).1 h_loc_10948).2.2.2
  have hle : ∀ x, Alg_102 (G^[6] g₂) X'.y x → x ∈ X'.z.A := fun x hx => hA' x (alg_111 hx (by omega))
  have hyA : y ∈ X'.z.A := hle y (alg_111 h_loc_2424 (hG.le_iterate_of_growth 6 g₂))
  have h_inj_43 : ∀ f ∈ Φ, ε.j f ∈ X'.z.A ∧ X'.z.val (ε.j f) = X.z.val f := fun f hf => ε.val f (h_mem_2435 f hf)
  have h_le_5147 : 1 + y ∈ X'.z.A := add_mem (one_mem _) hyA
  have h_loc_23618 : X'.z.val (1 + y) = 1 + u := by rw [has_value_at_add _ (one_mem _) hyA, val_100, hyv]
  have hy1 : 1 + y ≠ 0 := fun h => by
    rw [h, place_val_zero] at h_loc_23618
    have : (0 : ℚ) < 1 + u := by positivity
    exact this.ne h_loc_23618
  have hq := val_aeval_div _ X'.isLocal h_le_5147 hyA (by rw [hyv]; exact hu0)
  rw [h_loc_23618, hyv] at hq
  have h_le_7367 : ∀ b, X'.D b (1 + y) / (1 + y) ∈ X'.z.A := fun b =>
    hle _ (sized_family_estimate sz hG (polynomial_size_bounds_mono_2 hX' ((hG.weight_lt_of_boundary_bound g₂).le.trans (hG.weight_lt_of_boundary_bound (G g₂)).le)) b (algebraic_size_one_add sz hG hX' h_loc_2424))
  have h_mem_859 : ∀ f ∈ Φ, ∀ b, X'.D b (ε.j f) / ε.j f ∈ X'.z.A := fun f hf b =>
    hle _ (alg_111 (sized_family_estimate sz hG hX' b (h_mem_567 f hf)) (hG.iterate_le_size_add_mul (by norm_num) le_rfl))
  have height_ratio_le : ∀ f ∈ Φ, ∀ k : ℤ, X'.z.val (ε.j f / y ^ k) = X.z.val f / u ^ k := fun f hf k => by
    obtain ⟨h_mem_2162, h_loc_17970⟩ := zpow_mem_and_val _ X'.isLocal hyA (by rw [hyv]; exact hu0) k
    rw [(val_aeval_div _ X'.isLocal (h_inj_43 f hf).1 h_mem_2162 (by rw [h_loc_17970, hyv]; exact zpow_ne_zero _ hu0)).2, h_loc_17970, hyv, (h_inj_43 f hf).2]
  have hsplit : ∀ f ∈ Φ, ∀ k : ℤ, X'.row X'.D (ε.j f / y ^ k) =
      X'.row X'.D (ε.j f) - ((k : ℚ) * ((1 + u) / u)) • X'.row X'.D (1 + y) := fun f hf k => by
    funext b
    have h_loc_13787 : ε.j f ≠ 0 := (map_ne_zero ε.j).2 (h0 f hf)
    have hm := mul_mem hq.1 (h_le_7367 b)
    simp only [AnalyticLocalSection.row, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    rw [log_deriv_div_zpow _ h_loc_13787 hy0, log_deriv_one_add_transform _ hy0 hy1, val_sub_1 _ (h_mem_859 f hf b)
      (mul_mem (intCast_mem _ k) hm), residue_congr_mul _ (intCast_mem _ k) hm, val_int_cast, residue_congr_mul _ hq.1 (h_le_7367 b), hq.2]
    ring
  obtain ⟨e, σ, he, h_mem_588⟩ := exists_descended_action ε.e e' lie_bracket_eq_zero_of_ne
  have hm : ∀ f ∈ Φ, ∀ a, (e *ᵥ X.row X.D f) a = (e' *ᵥ X'.row X'.D (ε.j f)) (σ a) := fun f hf a => by
    rw [row_map_eq_mul_vec ext ε f (h_mem_423 f hf)]
    exact h_mem_588 _ a
  have h_mem_2158 : ∀ f ∈ Φ, ε.j f ∈ Φ' := fun f hf => hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
    ⟨(⟨f, hf⟩, 0), by simp, by simp⟩)) ((map_ne_zero ε.j).2 (h0 f hf))
  have hΛ : paired_integrals_eq_diagonal (E ∪ B) + J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ paired_integrals_eq_diagonal E + J / (g + 1) := by
    have h_loc_9518 : paired_integrals_eq_diagonal (E ∪ B) ≤ paired_integrals_eq_diagonal E + paired_integrals_eq_diagonal B := by
      have h := Finset.sum_union_inter (s₁ := E) (s₂ := B) (f := fun q : Nat.Primes => Real.log (q : ℕ))
      have h_loc_23187 : 0 ≤ ∑ q ∈ E ∩ B, Real.log (q : ℕ) := Finset.sum_nonneg fun q _ => Real.log_natCast_nonneg _
      simp only [paired_integrals_eq_diagonal]
      linarith
    have h_le_3581 : g ≤ G^[6] g₂ := h_le_4981.trans (hG.le_iterate_of_growth 6 g₂)
    have h_loc_7714 : (g : ℝ) ≤ G^[6] g₂ := by exact_mod_cast h_le_3581
    have hd : J / ((4 * G^[6] g₂ + 2 : ℕ) + 1) ≤ J / (2 * (g + 1)) :=
      div_le_div_of_nonneg_left blo_104 (by positivity) (by push_cast; linarith)
    have hb : paired_integrals_eq_diagonal B ≤ J / (2 * (g + 1)) := by rw [le_div_iff₀ (by positivity)]; linarith
    have hh : J / (2 * (g + 1)) + J / (2 * (g + 1)) = J / (g + 1) := by field_simp; ring
    linarith
  refine ⟨e, he, rational_matrix_place_bounds (B := B) (R := R) (u := (u : ℚ))
    (m₁ := fun a => (e' *ᵥ X'.row X'.D (1 + y)) (σ a)) (fun f a => ?_) (fun q hq f a => ?_)
    (fun q f k hk hunit a => ?_) (fun q hq a => ?_) hlo_168⟩
  · rw [hm f f.2 a]
    have h := h_loc_24452 none (ε.j f) (h_mem_2158 f f.2) (fun q h => by cases h) (σ a)
    simp only [rational_place_norm, bound, Option.elim] at h
    exact h.trans (Real.exp_le_exp.2 hΛ)
  · rw [hm f f.2 a]
    have h := h_loc_24452 (some q) (ε.j f) (h_mem_2158 f f.2) (fun q' h h' => by
      obtain rfl := Option.some.inj h
      exact absurd (Finset.mem_union.2 hq) h') (σ a)
    simp only [rational_place_norm, bound, Option.elim] at h
    exact_mod_cast h
  · have h_mem_1724 : k ∈ Finset.Icc (-(R : ℤ)) R := Finset.mem_Icc.2 (abs_le.1 hk)
    have hmem : ε.j f / y ^ k ∈ Φ' := hsub _ (Finset.mem_insert_of_mem (Finset.mem_image.2
      ⟨(f, k), Finset.mem_product.2 ⟨Finset.mem_univ _, h_mem_1724⟩, rfl⟩))
      (div_ne_zero ((map_ne_zero ε.j).2 (h0 f f.2)) (zpow_ne_zero _ hy0))
    have h := h_loc_24452 (some q) _ hmem (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [rational_place_norm, Option.elim]
      rw [height_ratio_le f f.2 k, hunit, Rat.cast_one]) (σ a)
    rw [hsplit f f.2 k, Matrix.mulVec_sub, Matrix.mulVec_smul] at h
    simp only [rational_place_norm, bound, Option.elim, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, mul_assoc] at h
    rw [hm f f.2 a]
    exact_mod_cast h
  · have h := h_loc_24452 (some q) _ (hsub _ (Finset.mem_insert_self _ _) hy1) (fun q' h _ => by
      obtain rfl := Option.some.inj h
      simp only [rational_place_norm, Option.elim]
      rw [h_loc_23618, hq, Rat.cast_one]) (σ a)
    simp only [rational_place_norm, bound, Option.elim] at h
    exact_mod_cast h

end w_arith.V.EffectiveHeightBounds.Moc_101
