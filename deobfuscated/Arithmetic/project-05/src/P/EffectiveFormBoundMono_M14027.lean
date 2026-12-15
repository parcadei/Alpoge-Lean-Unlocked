module
public import P.Sized_M15158

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem lem_100 (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem effective_form_bound_mono {σ : Type} {e e' : ℕ} {Q : MvPolynomial σ ℤ} (h : Bounded_1 e Q)
    (he : e ≤ e') : Bounded_1 e' Q :=
  ⟨h.1.trans he, h.2.trans (Nat.pow_le_pow_right (by norm_num) he)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {a : K} {e e' : ℕ}
    (h : Alg_102 e y a) (he : e ≤ e') : Alg_102 e' y a := by
  obtain ⟨H, hH, hb, hz⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hb he, hz⟩

private theorem bounded_of_variable_or_constant {σ : Type} (e : ℕ) : Bounded_1 e (1 : MvPolynomial σ ℤ) := by
  refine ⟨by simp, ?_⟩
  rw [MvPolynomial.support_one]
  simpa using Nat.one_le_two_pow

private theorem alg_of_size_mul (hS : Pol_100.EquivariantRadialContraction G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a b : P.K} (ha : Alg_102 e (P.x ∘ T) a) (hb : Alg_102 e (P.x ∘ T) b) :
    Alg_102 (G e) (P.x ∘ T) (a * b) :=
  (hS.1 (indexed_field_of_independent_coordinates P T hind) e a b ha hb).2.1

private theorem alg_of_size_inv_1 (hS : Pol_100.EquivariantRadialContraction G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : Alg_102 e (P.x ∘ T) a) : Alg_102 (G e) (P.x ∘ T) a⁻¹ :=
  (hS.1 (indexed_field_of_independent_coordinates P T hind) e a a ha ha).2.2.2.1

private theorem alg_of_size_int_cast_1 (hS : Pol_100.EquivariantRadialContraction G) (hind : AlgebraicIndependent ℚ (P.x ∘ T)) {e : ℕ}
    {a : P.K} (ha : Alg_102 e (P.x ∘ T) a) (m : ℤ) (hm : m.natAbs ≤ 2 ^ e) :
    Alg_102 (G e) (P.x ∘ T) (m : P.K) :=
  (hS.1 (indexed_field_of_independent_coordinates P T hind) e a a ha ha).2.2.2.2.2 m hm

theorem jacobian_eq_prod_inv (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) :
    P.der_117 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := by
  classical
  have hM : (Matrix.of fun i j => P.aev_100 j ((P.x ∘ T) i) / (P.x ∘ T) i) =
      Matrix.diagonal fun i => (P.x (T i))⁻¹ := by
    ext i j
    by_cases h : i = j
    · subst h; simp [hD i i]
    · simp [hD i j, h]
  rw [Pair.der_117, hM, Matrix.det_diagonal, Finset.prod_inv_distrib]

theorem coordinate_algebraic_size_bound (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hP : height_index_condition g P T)
    (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {t : ℕ} (u : Fin t → P.K) (hu : ∀ l, Quo_100 g P.x (u l)) :
    (∀ b, Alg_102 (G^[6] g) (P.x ∘ T) (P.x b) ∧ Alg_102 (G^[6] g) (P.x ∘ T) (P.x b)⁻¹) ∧
    (∀ i b, Alg_102 (G^[6] g) (P.x ∘ T) (P.x i / P.x b)) ∧
    (∀ l, Alg_102 (G^[6] g) (P.x ∘ T) (u l) ∧ Alg_102 (G^[6] g) (P.x ∘ T) (u l)⁻¹) ∧
    (∀ I I' : Fin P.n → Fin t, Alg_102 (G^[6] g) (P.x ∘ T) (P.der_117 (u ∘ I)) ∧
      Alg_102 (G^[6] g) (P.x ∘ T) (P.der_117 (u ∘ I))⁻¹ ∧
      Alg_102 (G^[6] g) (P.x ∘ T) (P.der_117 (u ∘ I') / P.der_117 (u ∘ I))) ∧
    ∀ j b, Alg_102 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) ∧
      Alg_102 (G^[6] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ := by
  classical
  obtain ⟨hMr, hind, hx, hg⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h_le_6398 : P.n ≤ P.M + 1 := by simpa using Fintype.card_le_of_injective T hT
  have hr : 0 < P.r := by obtain ⟨j, -⟩ := P.proper; exact Fin.pos j
  have h0 : g ≤ G g := lem_100 hG g
  have h1 : G g ≤ G^[2] g := lem_100 hG _
  have h2 : G^[2] g ≤ G^[3] g := lem_100 hG _
  have h3 : G^[3] g ≤ G^[4] g := lem_100 hG _
  have h4 : G^[4] g ≤ G^[5] g := lem_100 hG _
  have h5 : G^[5] g ≤ G^[6] g := lem_100 hG _
  have hn : P.n ≤ G g := by omega
  have hx1 : ∀ b, Alg_102 (G g) (P.x ∘ T) (P.x b) := fun b => alg_111 (hx b) h0
  have hxi : ∀ b, Alg_102 (G g) (P.x ∘ T) (P.x b)⁻¹ := fun b => alg_of_size_inv_1 hS hind (hx b)
  have log_height_rat_cast_le_1 : ∀ i b, Alg_102 (G^[2] g) (P.x ∘ T) (P.x i / P.x b) := fun i b => by
    rw [div_eq_mul_inv]; exact alg_of_size_mul hS hind (hx1 i) (hxi b)
  have hu1 : ∀ l, Alg_102 (G g) (P.x ∘ T) (u l) := fun l =>
    (hS.2.1 (indexed_field_of_independent_coordinates P T hind) g (Fin (P.M + 1))).1 P.x (u l) hx (hu l)
  have hui : ∀ l, Alg_102 (G^[2] g) (P.x ∘ T) (u l)⁻¹ := fun l => alg_of_size_inv_1 hS hind (hu1 l)
  have extended_function_family :
      ∀ j, (indexed_field_of_independent_coordinates P T hind).Inv_100 (G g) (fun i => P.aev_100 j ((indexed_field_of_independent_coordinates P T hind).y i)) := by
    intro j
    refine ⟨?_, (Fintype.card_fin P.n).le.trans hn, fun l => ?_⟩
    · change Fintype.card (Fin P.n) ≤ G g
      rw [Fintype.card_fin]; exact hn
    change Alg_102 (G g) (P.x ∘ T) (P.aev_100 j (P.x (T l)))
    rw [hD l j]
    split_ifs
    · simpa using alg_of_size_int_cast_1 hS hind (hx 0) 1 (by simpa using Nat.one_le_two_pow)
    · simpa using alg_of_size_int_cast_1 hS hind (hx 0) 0 (by simp)
  have hdu : ∀ j l, Alg_102 (G^[2] g) (P.x ∘ T) (P.aev_100 j (u l)) := fun j l =>
    hS.2.2.2.2.2.2.2.1 (indexed_field_of_independent_coordinates P T hind) (G g) (P.aev_100 j) (u l) (extended_function_family j) (hu1 l)
  have h_loc_576 : ∀ (I : Fin P.n → Fin t) i j,
      Alg_102 (G^[3] g) (P.x ∘ T) (P.aev_100 j ((u ∘ I) i) / (u ∘ I) i) := fun I i j => by
    rw [div_eq_mul_inv]; exact alg_of_size_mul hS hind (hdu j _) (hui _)
  have h_loc_2086 : ∀ I : Fin P.n → Fin t, Alg_102 (G^[4] g) (P.x ∘ T) (P.der_117 (u ∘ I)) :=
    fun I => (hS.2.1 (indexed_field_of_independent_coordinates P T hind) (G^[3] g) (Fin P.n)).2 _
      (by rw [Fintype.card_fin]; omega) (fun i j => h_loc_576 I i j)
  have h_loc_20442 : ∀ I : Fin P.n → Fin t, Alg_102 (G^[5] g) (P.x ∘ T) (P.der_117 (u ∘ I))⁻¹ :=
    fun I => alg_of_size_inv_1 hS hind (h_loc_2086 I)
  have complex_function_pairing : ∀ j b, Alg_102 (G^[3] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j)) :=
    fun j b => (hS.2.1 (indexed_field_of_independent_coordinates P T hind) (G^[2] g) (Fin (P.M + 1))).1 (fun i => P.x i / P.x b) _
      (fun i => log_height_rat_cast_le_1 i b)
      ⟨P.g j, 1, effective_form_bound_mono (hg j) (by omega), bounded_of_variable_or_constant _, by simp,
        by rw [map_one]; exact one_mul _⟩
  have h_loc_3024 : ∀ j b, Alg_102 (G^[4] g) (P.x ∘ T) (aeval (fun i => P.x i / P.x b) (P.g j))⁻¹ :=
    fun j b => alg_of_size_inv_1 hS hind (complex_function_pairing j b)
  refine ⟨fun b => ⟨alg_111 (hx b) (by omega), alg_111 (hxi b) (by omega)⟩,
    fun i b => alg_111 (log_height_rat_cast_le_1 i b) (by omega),
    fun l => ⟨alg_111 (hu1 l) (by omega), alg_111 (hui l) (by omega)⟩,
    fun I I' => ⟨alg_111 (h_loc_2086 I) (by omega), alg_111 (h_loc_20442 I) (by omega), ?_⟩,
    fun j b => ⟨alg_111 (complex_function_pairing j b) (by omega),
      alg_111 (h_loc_3024 j b) (by omega)⟩⟩
  rw [div_eq_mul_inv]
  exact alg_of_size_mul hS hind (alg_111 (h_loc_2086 I') h4) (h_loc_20442 I)

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
