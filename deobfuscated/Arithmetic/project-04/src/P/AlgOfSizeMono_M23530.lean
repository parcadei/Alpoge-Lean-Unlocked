module
public import P.EffectiveFormBoundMono_M14027
public import P.WindowDimensionLeIterate_M35244

@[expose] public section

noncomputable section
namespace w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
open AbcStatement_1 NumberField MvPolynomial w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.weighted_order_bound

variable {G : ℕ → ℕ} {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)}

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ}
    (h : Alg_102 g y x) (hg : g ≤ g') : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, he⟩ := h
  exact ⟨H, hH, ⟨hb.1.trans hg, hb.2.trans (Nat.pow_le_pow_right two_pos hg)⟩, he⟩

private theorem scale_error_le_fourth_pow (hP : height_index_condition g P T) : P.n ≤ g := by
  have h1 := Fintype.card_le_of_injective T fun a b h => hP.2.1.injective (congrArg P.x h)
  simp only [Fintype.card_fin] at h1
  obtain ⟨j, -⟩ := P.proper
  have h2 := hP.1
  have h3 := j.pos
  omega

theorem alg_of_size_and_inv (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {m k N : ℕ}
    {f : Fin N → P.K} (hf : height_pair_condition_1 g P T m k f) :
    (∀ i, Alg_102 (G^[6] g) (P.x ∘ T) (f i) ∧ Alg_102 (G^[6] g) (P.x ∘ T) (f i)⁻¹) ∧
    ∀ J : P.K, Alg_102 (G^[6] g) (P.x ∘ T) J → ∀ i b,
      Alg_102 (G^[8] g) (P.x ∘ T) (P.x b ^ k * J ^ m / f i) := by
  classical
  obtain ⟨h_mem_1466, h_loc_22492, -⟩ := hS
  obtain ⟨hP, uniform_intermediate_valuation_condition_1, hq⟩ := hf
  have hmono : ∀ {i j : ℕ}, i ≤ j → G^[i] g ≤ G^[j] g := fun hij => hG.iterate_le_size_add_mul hij le_rfl
  have hs : ∀ i, G (G^[i] g) = G^[i + 1] g := fun i => (Function.iterate_succ_apply' G i g).symm
  have hind : AlgebraicIndependent ℚ (P.x ∘ T) := hP.2.1
  let E := indexed_field_of_independent_coordinates P T hind
  have hx : ∀ b, Alg_102 g (P.x ∘ T) (P.x b) := hP.2.2.1
  have up : ∀ {i j : ℕ} {a : P.K}, Alg_102 (G^[i] g) (P.x ∘ T) a → i ≤ j →
      Alg_102 (G^[j] g) (P.x ∘ T) a :=
    fun h hij => alg_111 h (hmono hij)
  have mul : ∀ {i} {a b : P.K}, Alg_102 (G^[i] g) (P.x ∘ T) a → Alg_102 (G^[i] g) (P.x ∘ T) b →
      Alg_102 (G^[i + 1] g) (P.x ∘ T) (a * b) := fun ha hb => by
    rw [← hs]; exact (h_mem_1466 E _ _ _ ha hb).2.1
  have inv : ∀ {i} {a : P.K}, Alg_102 (G^[i] g) (P.x ∘ T) a →
      Alg_102 (G^[i + 1] g) (P.x ∘ T) a⁻¹ :=
    fun ha => by rw [← hs]; exact (h_mem_1466 E _ _ _ ha ha).2.2.2.1
  have hxi : ∀ i b, Alg_102 (G^[i] g) (P.x ∘ T) (P.x b) := fun i b =>
    up (i := 0) (hx b) (Nat.zero_le i)
  have zero : ∀ i, Alg_102 (G^[i + 1] g) (P.x ∘ T) (0 : P.K) := fun i => by
    have h := (h_mem_1466 E _ _ _ (hxi i 0) (hxi i 0)).2.2.2.2.2 0 (by simp)
    rw [hs, Int.cast_zero] at h
    exact h
  have det : ∀ {i} {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι P.K),
      Fintype.card ι ≤ G^[i] g → (∀ a b, Alg_102 (G^[i] g) (P.x ∘ T) (A a b)) →
      Alg_102 (G^[i + 1] g) (P.x ∘ T) A.det := fun A hc hA => by
    rw [← hs]; exact (h_loc_22492 E _ _).2 A hc hA
  have diag : ∀ (i : ℕ) {ι : Type} [Fintype ι] [DecidableEq ι] (v : ι → P.K),
      Fintype.card ι ≤ G^[i + 1] g →
      (∀ a, Alg_102 (G^[i + 1] g) (P.x ∘ T) (v a)) →
      Alg_102 (G^[i + 2] g) (P.x ∘ T) (Matrix.diagonal v).det := fun i _ _ _ v hc wed_100 => by
    refine det (i := i + 1) _ hc fun a b => ?_
    rw [Matrix.diagonal_apply]
    split_ifs
    · exact wed_100 a
    · exact zero i
  have blo_104 : P.der_117 (P.x ∘ T) = (∏ i, P.x (T i))⁻¹ := jacobian_eq_prod_inv hD
  have h_loc_16021 : P.der_117 (P.x ∘ T) ^ m ≠ 0 := by
    rw [blo_104]
    exact pow_ne_zero _ (inv_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => P.x_ne _))
  have h_mem_2078 : P.der_117 (P.x ∘ T) ^ m =
      (Matrix.diagonal fun p : Fin P.n × Fin m => (P.x (T p.1))⁻¹).det := by
    rw [Matrix.det_diagonal, Fintype.prod_prod_type, blo_104]
    simp [Finset.prod_pow, Finset.prod_inv_distrib]
  have hJs : Alg_102 (G^[2] g) (P.x ∘ T) (P.der_117 (P.x ∘ T) ^ m) := by
    rw [h_mem_2078]
    refine diag 0 _ ?_ fun p => ?_
    · rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      exact hG.mat_101 (i := 0) (scale_error_le_fourth_pow hP) (by simp; omega)
    · exact inv (i := 0) (hx _)
  have hf1 : ∀ i, Alg_102 (G^[3] g) (P.x ∘ T) (f i) := fun i => by
    have h_mem_1918 : Alg_102 (G^[1] g) (P.x ∘ T) (f i / P.der_117 (P.x ∘ T) ^ m) := by
      rw [Function.iterate_one]; exact (h_loc_22492 E g _).1 P.x _ hx (hq i)
    have h := mul (up h_mem_1918 (by norm_num)) hJs
    rwa [div_mul_cancel₀ _ h_loc_16021] at h
  have hf : ∀ i, Alg_102 (G^[6] g) (P.x ∘ T) (f i) ∧ Alg_102 (G^[6] g) (P.x ∘ T) (f i)⁻¹ :=
    fun i => ⟨up (hf1 i) (by norm_num), up (inv (hf1 i)) (by norm_num)⟩
  refine ⟨hf, fun J h_arg_5310 i b => ?_⟩
  have height_bound_prod : P.x b ^ k * J ^ m / f i = (Matrix.diagonal (Sum.elim (fun _ : Fin k => P.x b)
      (Sum.elim (fun _ : Fin m => J) fun _ : Unit => (f i)⁻¹))).det := by
    rw [Matrix.det_diagonal, Fintype.prod_sum_type, Fintype.prod_sum_type]
    simp [div_eq_mul_inv, mul_assoc]
  rw [height_bound_prod]
  refine up (diag 5 _ ?_ fun a => ?_) (by norm_num)
  · simp only [Fintype.card_sum, Fintype.card_fin, Fintype.card_unit]
    have := hG.add_le_iterate_succ_of_le_iterate_2 (5 + 1) g
    omega
  · rcases a with a | a | a
    · exact hxi _ b
    · exact h_arg_5310
    · exact (hf i).2

theorem sized_of_quotients (hG : Num_100 G) (hS : Pol_100.EquivariantRadialContraction G) (hD : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {m k N t : ℕ}
    {f : Fin N → P.K} (hf : height_pair_condition_1 g P T m k f) (ht : t ≤ g) {u : Fin t → P.K}
    (hu : ∀ l, Quo_100 g P.x (u l)) :
    Sized_1 P T (G^[8] g) m k u f := by
  obtain ⟨hc, hr, hu', hj, complex_function_pairing⟩ := coordinate_algebraic_size_bound hG hS hf.1 hD u hu
  obtain ⟨h_loc_2874, hquot⟩ := alg_of_size_and_inv hG hS hD hf
  have up : ∀ {a : P.K}, Alg_102 (G^[6] g) (P.x ∘ T) a → Alg_102 (G^[8] g) (P.x ∘ T) a :=
    fun h => alg_111 h (hG.iterate_le_size_add_mul (by norm_num) le_rfl)
  have hM : P.M ≤ g := by have := hf.1.1; omega
  exact {
    card := window_dimension_le_iterate hG (scale_error_le_fourth_pow hf.1) hM ht
    coord := fun b => ⟨up (hc b).1, up (hc b).2⟩
    ratio := fun i b => up (hr i b)
    unit := fun l => ⟨up (hu' l).1, up (hu' l).2⟩
    jac := fun I I' => ⟨up (hj I I').1, up (hj I I').2.1, up (hj I I').2.2⟩
    form := fun j b => ⟨up (complex_function_pairing j b).1, up (complex_function_pairing j b).2⟩
    sec := fun i => ⟨up (h_loc_2874 i).1, up (h_loc_2874 i).2⟩
    quot := fun I b i => hquot _ (hj I I).1 i b }

end w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_condition_4
