module
public import P.RowDependenceOrExistsInvertibleMinor_M94473
public import P.Value_M42907

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open NumberField Height Module MvPolynomial AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

namespace NumberFieldExtension

private theorem lem_100 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  (Nat.le_add_right b 2).trans ((Nat.le_self_pow (by omega) _).trans (hG.2 b))

private theorem iterate_mono_of_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) {i j : ℕ} (hij : i ≤ j) : G^[i] b ≤ G^[j] b :=
  (monotone_nat_of_le_succ (f := fun k => G^[k] b) fun k => by
    show G^[k] b ≤ G^[k + 1] b
    rw [Function.iterate_succ_apply']
    exact lem_100 hG _) hij

private theorem two_mul_add_one_le_prime_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b + 1 ≤ G b := by
  have h1 : (b + 2) ^ 2 ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  nlinarith [hG.2 b]

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P 0).1 h hP

private theorem degree_coeff_bound_variable {σ : Type} (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 1 1 0 0).2.2.1 i

private theorem bounded_int_const {σ : Type} {g : ℕ} (a : ℤ) (ha : a.natAbs ≤ 2 ^ g) : Bounded_1 g (C a : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 a ha

private theorem mv_polynomial_mul_bounded_add {σ : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

private theorem bounded_rename_of_le {σ τ : Type} {g : ℕ} {P : MvPolynomial σ ℤ} (f : σ → τ) (hP : Bounded_1 g P) :
    Bounded_1 g (rename f P) :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g P 0).2.2.2.2.2.2.2.2.2.1 hP f

private theorem bounded_sum_of_card_le_pow_two {σ ι : Type} {g : ℕ} (s : Finset ι) (f : ι → MvPolynomial σ ℤ)
    (hf : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ ι g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f hf).1

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, effective_form_bound_mono h hb, he⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {w : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, h0, he⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) : Alg_102 g y 0 :=
  ⟨X none, X_ne_zero _, effective_form_bound_mono hg (degree_coeff_bound_variable none), by simp⟩

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 2 ≤ g) : Alg_102 g y 1 := by
  have hL := bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 1 g (X none) (C (-1))
  have h2 : Bounded_1 2 (X none + C (-1) : MvPolynomial (Option τ) ℤ) :=
    hL.2.2.2.2.2.1 (hL.2.2.1 none) (hL.2.2.2.1 (-1) (by norm_num))
  have e : (X none - 1 : MvPolynomial (Option τ) ℤ) = X none + C (-1) := by simp [sub_eq_add_neg]
  refine ⟨X none - 1, fun h => ?_, ?_, by simp⟩
  · have := congrArg (eval fun _ => (0 : ℤ)) h
    simp at this
  · rw [e]
    exact (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) 2 g (X none + C (-1)) 0).1 hg h2

private theorem aeval_specialize_none {k : Type} [Field k] {r : ℕ} (θ : k)
    (q : MvPolynomial (Option (Fin (r + 1))) ℤ) {L : Type} [CommRing L] [Algebra k L]
    (y : Option (Fin (r + 1)) → L) (hy : y none = algebraMap k L θ) :
    aeval y q = aeval (y ∘ some) (GeneratedCotangent_1.specialise_1 θ q) := by
  unfold GeneratedCotangent_1.specialise_1
  induction q using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p n hp =>
    simp only [map_mul, hp, aeval_X]
    congr 1
    cases n with
    | none => simp [hy]
    | some l => simp

variable {C : Type} [Field C] [CharZero C]

private def value_1 {ι : Type} (W : ι → C) (i : ι) : gen W := ⟨W i, IntermediateField.subset_adjoin _ _ ⟨i, rfl⟩⟩

private theorem place_aeval {ι : Type} (W : ι → C) {σ : Type} (f : σ → gen W) (p : MvPolynomial σ ℤ) :
    ((aeval f p : gen W) : C) = aeval (fun o => (f o : C)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p o hp => simp [hp]

private theorem homogeneous_point_linear_constraints (S : SmoothHomogeneousPresentation) [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] {N p : ℕ}
    {g : ℕ} (θ : S.k) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (lam : Fin p × Fin S.ω.g → S.E)
    (y : Fin N × Fin (S.r + 1) → C) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1)) (h_le_6218 : S.ω.g ≤ g)
    (hc : ∀ a b l, Sized_1 g θ (S.ω.c a b l)) (j : Fin N) (hn : 0 < n j ∧ n j ≤ g) (i : Fin p)
    (l : Fin (S.r + 1)) : Quo_100 (2 * g + 1) (value_1 (theta_coordinate_products θ lam y)) (coeff S θ lam y hθ n o j i l) := by
  choose q hq hqc using fun a => hc a (o j) l
  let f : Option (Fin (S.r + 1)) → Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) :=
    fun o' => o'.elim none fun l' => some (Sum.inr (j, l'))
  have form_nonneg_of_mem : (n j : C) ≠ 0 := Nat.cast_ne_zero.2 hn.1.ne'
  refine ⟨∑ a, X (some (Sum.inl (i, a))) * rename f (q a), MvPolynomial.C (n j : ℤ), ?_, ?_, ?_, ?_⟩
  · refine effective_form_bound_mono ?_ (bounded_sum_of_card_le_pow_two Finset.univ _ fun a _ => mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (bounded_rename_of_le f (hq a)))
    rw [Finset.card_univ, Fintype.card_fin]
    omega
  · exact bounded_int_const _ (by rw [Int.natAbs_natCast]; exact (hn.2.trans (by omega : g ≤ 2 * g + 1)).trans Nat.lt_two_pow_self.le)
  · intro h
    have h' := congrArg Subtype.val h
    rw [place_aeval] at h'
    simp at h'
    omega
  · apply Subtype.ext
    have h_loc_5629 : ∀ a, aeval (fun o' => (value_1 (theta_coordinate_products θ lam y) (f o') : C)) (q a) =
        aeval (fun m => y (j, m)) (S.ω.c a (o j) l) := by
      intro a
      rw [aeval_specialize_none θ (q a) _ rfl, hqc a]
      rfl
    rw [MulMemClass.coe_mul, place_aeval, place_aeval]
    show _ * chart_coordinate_entry S lam y n o j i l = _
    simp only [chart_coordinate_entry, aeval_C, map_sum, map_mul, aeval_X, aeval_rename, Function.comp_def, h_loc_5629]
    rw [eq_intCast, Int.cast_natCast, mul_inv_cancel_left₀ form_nonneg_of_mem]
    rfl

end NumberFieldExtension

open NumberFieldExtension in
theorem primitive_element_coordinate_bound_1 {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (S : SmoothHomogeneousPresentation) (g : ℕ) (θ : S.k)
    (hS : S.homogeneous_chart_data g θ) (hθ : IntermediateField.adjoin ℚ {θ} = ⊤) (C : Type) [Field C] [CharZero C]
    [Algebra S.k C] [Algebra S.E C] [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ)
    (o : Fin N → Fin (S.r + 1)) (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E)
    (homogeneous_pred : ∀ i, Exceptional_1 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l))) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))))
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i))
    (aev_100 : Basis (Fin T₀.card) (gen (theta_coordinate_products θ lam y)) (Derivation ℚ (gen (theta_coordinate_products θ lam y)) (gen (theta_coordinate_products θ lam y))))
    (h_loc_16134 : GeometricAuxiliaryHypotheses.admissible_multi_index (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100) (height_index_map T₀)) (j₀ : Fin N) (J₀ : Fin T₀.card → Fin p)
    (h0 : row_100 S θ lam y hθ n o j₀ aev_100 J₀ ≠ 0) :
    (∀ J, Quo_100 (G^[20] m) (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x
      (row_100 S θ lam y hθ n o j₀ aev_100 J / row_100 S θ lam y hθ n o j₀ aev_100 J₀)) ∧
    ∀ J, Alg_102 (G^[20] m) ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x ∘ height_index_map T₀) (row_100 S θ lam y hθ n o j₀ aev_100 J) := by
  have h_loc_24806 := derivation_independence_bound hL hG (theta_coordinate_products θ lam y) T₀ aev_100 m hcard hind log_height_le_of_size_bound
  obtain ⟨h_mem_1466, h_loc_22492, -, -, har_101, -, -, h_loc_4808, -⟩ := hL
  obtain ⟨_, hD, -⟩ := hS
  let E : FinitelyIndexedField :=
    { K := gen (theta_coordinate_products θ lam y)
      τ := Fin T₀.card
      y := (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x ∘ height_index_map T₀
      indep := h_loc_24806.2.1 }
  have par_101 : 2 ≤ m := by omega
  have h_measurable_43 : m ≤ G m := lem_100 hG m
  have hTm : T₀.card ≤ m := (Finset.card_le_univ T₀).trans (by omega)
  have differential_eq : G m ≤ G (G m) := lem_100 hG _
  have lift_compatibility_1 : G (G m) ≤ G (G (G m)) := lem_100 hG _
  have h_loc_6888 := two_mul_add_one_le_prime_window hG m
  have hτ : ∀ b, T₀.card ≤ b → Fintype.card E.τ ≤ b := fun b h => (Fintype.card_fin _).trans_le h
  have hx : ∀ b, Alg_102 (G m) E.y ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x b) := h_loc_24806.2.2.1
  have com_102 : ∀ i, Alg_102 (G m) E.y (value_1 (theta_coordinate_products θ lam y) i) := by
    intro i
    by_cases hi : theta_coordinate_products θ lam y i = 0
    · have h_loc_23187 : value_1 (theta_coordinate_products θ lam y) i = 0 := Subtype.ext hi
      rw [h_loc_23187]
      exact zero_alg_of_size _ (by omega)
    · have h1 : value_1 (theta_coordinate_products θ lam y) i = (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x (Fintype.equivFin _ i).succ :=
        Subtype.ext (by simp [value_1, pair_of_derivation_basis, exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, hi])
      rw [h1]
      exact hx _
  have hcoeff : ∀ i l, Alg_102 (G (G m)) E.y (coeff S θ lam y hθ n o j₀ i l) := fun i l =>
    (h_loc_22492 E (G m) _).1 (value_1 (theta_coordinate_products θ lam y)) _ com_102
      (quot_of_size_mono (by omega)
        (homogeneous_point_linear_constraints S θ hθ lam y n o hD.2.2.2.2.2.1 hD.2.2.2.2.2.2.2 j₀ ⟨(hy j₀).1, (hy j₀).2.1⟩ i l))
  have hderiv : ∀ t l, Alg_102 (G (G m)) E.y (aev_100 t (exi_109 S θ lam y j₀ l)) := by
    intro t l
    refine h_loc_4808 E (G m) (aev_100 t) (exi_109 S θ lam y j₀ l)
      ⟨hτ _ (hTm.trans h_measurable_43), hτ _ (hTm.trans h_measurable_43), fun s => ?_⟩ (com_102 (some (Sum.inr (j₀, l))))
    show Alg_102 (G m) E.y (aev_100 t ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x (height_index_map T₀ s)))
    rw [show aev_100 t ((pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x (height_index_map T₀ s)) = if s = t then 1 else 0 from h_loc_16134 s t]
    split_ifs
    · exact alg_103 _ (by omega)
    · exact zero_alg_of_size _ (by omega)
  have hentry : ∀ (J : Fin T₀.card → Fin p) i t, Alg_102 (G (G (G m))) E.y
      (∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aev_100 t (exi_109 S θ lam y j₀ l)) := by
    intro J i t
    refine (h_loc_22492 E (G (G m)) _).1 (Sum.elim (fun rel_index_eq_map_mul_ker : Fin p × Fin (S.r + 1) => coeff S θ lam y hθ n o j₀ rel_index_eq_map_mul_ker.1 rel_index_eq_map_mul_ker.2)
      (fun tendsto_coeff_sum_smul : Fin T₀.card × Fin (S.r + 1) => aev_100 tendsto_coeff_sum_smul.1 (exi_109 S θ lam y j₀ tendsto_coeff_sum_smul.2))) _
      (fun rel_index_eq_map_mul_ker => ?_) ⟨∑ l, X (Sum.inl (J i, l)) * X (Sum.inr (t, l)), MvPolynomial.C 1, ?_, ?_, ?_, ?_⟩
    · rcases rel_index_eq_map_mul_ker with rel_index_eq_map_mul_ker | tendsto_coeff_sum_smul
      · exact hcoeff _ _
      · exact hderiv _ _
    · refine effective_form_bound_mono ?_ (bounded_sum_of_card_le_pow_two Finset.univ _ fun l _ => mv_polynomial_mul_bounded_add (degree_coeff_bound_variable _) (degree_coeff_bound_variable _))
      rw [Finset.card_univ, Fintype.card_fin]
      have := hD.2.2.2.1
      omega
    · exact bounded_int_const 1 (by simpa using Nat.one_le_two_pow)
    · simp
    · simp [map_sum]
  have h_loc_8800 : ∀ J, Alg_102 (G (G (G (G m)))) E.y (row_100 S θ lam y hθ n o j₀ aev_100 J) := fun J =>
    (h_loc_22492 E (G (G (G m))) (Fin T₀.card)).2
      (Matrix.of fun i t => ∑ l, coeff S θ lam y hθ n o j₀ (J i) l * aev_100 t (exi_109 S θ lam y j₀ l))
      (by rw [Fintype.card_fin]; omega) fun i t => hentry J i t
  have h_lt_382 : G m ≤ G^[6] m := iterate_mono_of_prime_power_window hG m (i := 1) (by norm_num)
  refine ⟨fun J => ?_, fun J => alg_111 (iterate_mono_of_prime_power_window hG m (i := 4) (by norm_num)) (h_loc_8800 J)⟩
  have hinv := (h_mem_1466 E _ _ _ (h_loc_8800 J₀) (h_loc_8800 J)).2.2.2.1
  have h_loc_12721 := (h_mem_1466 E (G (G (G (G (G m))))) _ _ (alg_111 (lem_100 hG _) (h_loc_8800 J)) hinv).2.1
  rw [div_eq_mul_inv]
  refine quot_of_size_mono (iterate_mono_of_prime_power_window hG m (i := 7) (by norm_num))
    (har_101 E _ _ (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).x _ ⟨hτ _ (hTm.trans (h_measurable_43.trans h_lt_382)),
      (Fintype.card_fin _).trans_le (h_loc_24806.1.trans h_lt_382), fun b => alg_111 h_lt_382 (hx b)⟩ h_loc_12721 ?_)
  exact (pair_of_derivation_basis (theta_coordinate_products θ lam y) aev_100).integral_comparison_eq.ge IntermediateField.mem_top

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
