module
public import P.ThetaCoordinateProducts_M73951
public import P.Value_M42907
public import P.PointCoordinateExtensionBound_M18571
public import P.Value_M81976
public import P.ExistsFiniteDerivationFamily_M82953
public import P.EffectiveFormBoundMono_M94007
public import P.Jump_M35996
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.AlgOfSizeMono_M72554
public import P.LogHeightLeSumLogHeight_M61191
public import P.Frames_M61224

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
open NumberField Height Module MvPolynomial AbcStatement_1 w_arith.V w_arith.V.EffectiveForm_1

private theorem algebraic_of_bounded_size {K τ : Type} [Field K] [CharZero K] {u : τ → K}
    (hu : AlgebraicIndependent ℚ u) {e : ℕ} {x : K} (hx : Alg_102 e u x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range u)) x := by
  obtain ⟨cont_diff_and_polynomial_of_linear_generators, hp0, hpx⟩ := Pol_100.PolynomialDescent_2.is_algebraic_adjoin_of_alg_of_size hu hx
  let f : Algebra.adjoin ℚ (Set.range u) →+* IntermediateField.adjoin ℚ (Set.range u) :=
    (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin ℚ (Set.range u))).toRingHom
  have hf : Function.Injective f := Subalgebra.inclusion_injective _
  refine ⟨cont_diff_and_polynomial_of_linear_generators.map f, (Polynomial.map_ne_zero_iff hf).2 hp0, ?_⟩
  rw [Polynomial.aeval_def, Polynomial.eval₂_map]
  rw [Polynomial.aeval_def] at hpx
  convert hpx using 2
  exact RingHom.ext fun _ => rfl

private theorem aeval_mem_and_residue {K F σ : Type} [Field K] [Field F] (z : FieldValuedPoint K F) (x : σ → K)
    (hx : ∀ i, x i ∈ z.A) (Q : MvPolynomial σ ℤ) :
    aeval x Q ∈ z.A ∧ z.val (aeval x Q) = aeval (fun i => z.val (x i)) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [aeval_C, aeval_C, eq_intCast (algebraMap ℤ K) a, eq_intCast (algebraMap ℤ F) a]
    exact ⟨intCast_mem z.A a, z.val_int_cast a⟩
  | add p p' hp hp' =>
    rw [map_add, map_add]
    exact ⟨add_mem hp.1 hp'.1, by rw [z.has_value_at_add hp.1 hp'.1, hp.2, hp'.2]⟩
  | mul_X p i hp =>
    rw [map_mul, map_mul, aeval_X, aeval_X]
    exact ⟨mul_mem hp.1 (hx i), by rw [z.residue_congr_mul hp.1 (hx i), hp.2]⟩

private theorem pair_bound_mono {g g' : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (h : g ≤ g')
    (hP : height_index_condition g P T) : height_index_condition g' P T := by
  obtain ⟨h1, h2, h3, h4⟩ := hP
  refine ⟨h1.trans h, h2, fun b => ?_, fun j => (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ _ (P.g j)).1 h (h4 j)⟩
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := h3 b
  exact ⟨H, h_ne_zero_173, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ H H).1 h h_loc_24104, h_loc_19150⟩

open Classical in
private def one_or_variable_of_coordinate {C ι : Type} [Field C] [Fintype ι] (W : ι → C) (b : Fin (Fintype.card ι + 1)) :
    MvPolynomial ι ℤ :=
  (Fin.cons 1 (fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else X ((Fintype.equivFin ι).symm b)) :
    Fin (Fintype.card ι + 1) → MvPolynomial ι ℤ) b

open Classical in
private def padded_nonzero_weight_coordinates {C F ι : Type} [Field C] [Field F] [Fintype ι] (W : ι → C) (x : ι → F) :
    Fin (Fintype.card ι + 1) → F :=
  Fin.cons (1 : F) fun b => if W ((Fintype.equivFin ι).symm b) = 0 then 1 else x ((Fintype.equivFin ι).symm b)

private theorem eval_indexed_relation_polynomial {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (b : Fin (Fintype.card ι + 1)) : aeval x (one_or_variable_of_coordinate W b) = padded_nonzero_weight_coordinates W x b := by
  classical
  induction b using Fin.cases with
  | zero => simp [one_or_variable_of_coordinate, padded_nonzero_weight_coordinates]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [one_or_variable_of_coordinate, padded_nonzero_weight_coordinates, h]

private theorem padded_coordinates_self {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C) :
    padded_nonzero_weight_coordinates W W = extend_finite_family W := by
  classical
  funext b
  induction b using Fin.cases with
  | zero => simp [padded_nonzero_weight_coordinates, extend_finite_family]
  | succ b => by_cases h : W ((Fintype.equivFin ι).symm b) = 0 <;> simp [padded_nonzero_weight_coordinates, extend_finite_family, indexed_coordinate, h]

private theorem coe_aeval_generators {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) : ((aeval (exists_embedding_tensor_retraction W) Q : gen W) : C) = aeval (extend_finite_family W) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp
  | add p p' hp hp' => simp [hp, hp']
  | mul_X p i hp => simp [hp, exists_embedding_tensor_retraction]

private theorem aeval_bind_indexed_relation {C F ι : Type} [Field C] [CharZero C] [Field F] [Fintype ι] (W : ι → C)
    (x : ι → F) (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval x (bind₁ (one_or_variable_of_coordinate W) Q) = aeval (padded_nonzero_weight_coordinates W x) Q := by
  rw [aeval_bind₁]
  exact congrArg (fun v => aeval v Q) (funext fun b => eval_indexed_relation_polynomial W x b)

private theorem aeval_generator_coe {C ι : Type} [Field C] [CharZero C] [Fintype ι] (W : ι → C)
    (Q : MvPolynomial (Fin (Fintype.card ι + 1)) ℤ) :
    aeval W (bind₁ (one_or_variable_of_coordinate W) Q) = ((aeval (exists_embedding_tensor_retraction W) Q : gen W) : C) := by
  rw [aeval_bind_indexed_relation, padded_coordinates_self, coe_aeval_generators]

private theorem point_val_zero_2 {K F : Type} [Field K] [Field F] (z : FieldValuedPoint K F) : z.val 0 = 0 := by
  rw [FieldValuedPoint.val, dif_pos (zero_mem z.A)]
  exact map_zero z.φ

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, analytic_polynomial_condition_of_special_linear, hab⟩ := hx
  exact ⟨a, b, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ a a).1 h ha, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ b b).1 h hb, analytic_polynomial_condition_of_special_linear, hab⟩

private theorem alg_of_size_mono_2 {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g w x) : Alg_102 g' w x := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := hx
  exact ⟨H, h_ne_zero_173, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ H H).1 h h_loc_24104, h_loc_19150⟩

theorem prime_power_window_coordinates {G : ℕ → ℕ} (h_loc_21843 : Num_100 G) (hT : GrowthDualityHypotheses G) (S : SmoothHomogeneousPresentation) (g : ℕ)
    (θ : S.k) (hS : S.homogeneous_chart_data g θ) (C : Type) [Field C] [CharZero C] [Algebra S.k C] [Algebra S.E C]
    [IsScalarTower S.k S.E C] (N p : ℕ) (n : Fin N → ℕ) (o : Fin N → Fin (S.r + 1))
    (y : Fin N × Fin (S.r + 1) → C) (lam : Fin p × Fin S.ω.g → S.E) (w : Derivation S.E C C → Fin p → C)
    (hN : 0 < N) (homogeneous_pred : ∀ i, Exceptional_1 g fun _ : Unit => lam i)
    (hy : ∀ j, 0 < n j ∧ n j ≤ g ∧ S.ω.projective_chart_condition_1 (o j) (fun l => y (j, l)) ∧ ∀ (D : Derivation S.E C C) i,
      ∑ b, lam (i, b) • S.ω.value_1 b (o j) (fun l => y (j, l)) D = n j • w D i)
    (h_loc_21743 : ∀ D, derivation_coordinate_condition_1 w D → D = 0) (m : ℕ) (hgm : g ≤ m)
    (hcard : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ m)
    (T₀ : Finset (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))))) (hT₀ : T₀.Nonempty)
    (hind : AlgebraicIndependent ℚ fun t : T₀ => theta_coordinate_products θ lam y t)
    (log_height_le_of_size_bound : ∀ i, Alg_102 m (fun t : T₀ => theta_coordinate_products θ lam y t) (theta_coordinate_products θ lam y i)) :
    ∃ h : MvPolynomial (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ, Bounded_1 (G^[90] m) h ∧
      aeval (theta_coordinate_products θ lam y) h ≠ 0 ∧ ∀ (F : Type) [Field F] [NumberField F]
      (x : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))) → F), Specialises_1 (theta_coordinate_products θ lam y) x →
      aeval x h ≠ 0 → ∀ T : Finset (FinitePlace F),
        (∀ v ∉ T, ∃ j, finite_place_coordinate_condition_1 S.ω.Λ v fun l => x (some (.inr (j, l)))) →
        ∑ i, logHeight₁ (x i) ≤ G^[90] m * ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal) +
          G^[90] (m + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
  classical
  obtain ⟨-, -, -, hmono, h_arg_3746, -⟩ := polynomial_presentation_property G h_loc_21843
  obtain ⟨hL, -, h_loc_19122, -, -, -, -, h_mem_412, h_mem_1663⟩ := hT
  have hS' := hS
  obtain ⟨_, hD, -⟩ := hS'
  have hθ : IntermediateField.adjoin ℚ {θ} = ⊤ := hD.1
  set W := theta_coordinate_products θ lam y with h_loc_14994
  have par_101 : m + 2 ≤ G m := by
    have h1 : m + 2 ≤ (m + 2) ^ (m + 2) := Nat.le_self_pow (by omega) _
    exact h1.trans (h_loc_21843.2 m)
  set m₁ := G m with h_arg_510
  have h_le_5321 : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 2 ≤ m₁ := by omega
  have h_le_3330 : g ≤ m₁ := by omega
  have hsz₁ : ∀ i, Alg_102 m₁ (fun t : T₀ => W t) (W i) := fun i => by
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ := log_height_le_of_size_bound i
    exact ⟨H, h_ne_zero_173, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ H H).1 (by omega) h_loc_24104, h_loc_19150⟩
  have halg : ∀ i, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range fun t : T₀ => W t)) (W i) :=
    fun i => algebraic_of_bounded_size hind (log_height_le_of_size_bound i)
  obtain ⟨aev_100, h_loc_16134⟩ := exists_integral_trace_denominator W T₀ hind halg
  set P := pair_of_derivation_basis W aev_100 with h_loc_20177
  have h_loc_24806 : height_index_condition (G m₁) P (height_index_map T₀) := derivation_independence_bound hL h_loc_21843 W T₀ aev_100 m₁ h_le_5321 hind hsz₁
  set j₀ : Fin N := ⟨0, hN⟩
  obtain ⟨J, h_loc_16021, h_loc_11055⟩ := point_coordinate_extension_bound S g θ hθ C N p n o y lam w hy h_loc_21743 T₀ hT₀ hind halg aev_100 j₀
  set f : Fin (T₀.card + 1) → P.K := fun s => row_100 S θ lam y hθ n o j₀ aev_100 (J s) with h_arg_5757
  obtain ⟨hQf, h_finite_2⟩ := primitive_element_coordinate_bound_1 hL h_loc_21843 S g θ hS hθ C N p n o y lam homogeneous_pred
    (fun j => ⟨(hy j).1, (hy j).2.1, (hy j).2.2.1⟩) m₁ h_le_3330 h_le_5321 T₀ hind hsz₁ aev_100 h_loc_16134 j₀ (J 0) h_loc_16021
  obtain ⟨B, h_arg_7143, h_le_2768, hB, h_arg_4117, h_loc_5752⟩ := exists_finite_derivation_family hL h_loc_21843 S g θ hS hθ C N p n o y lam w homogeneous_pred hy m₁ h_le_3330
    h_le_5321 T₀ hind hsz₁ aev_100 h_loc_16134 j₀ J
  set g₂ := G^[20] m₁ with h_arg_2433
  set g' := 2 * G g₂ with h_arg_9642
  have hle : ∀ i j b, i ≤ j → G^[i] b ≤ G^[j] b := fun i j b hij => hmono i j b b hij le_rfl
  have h_le_5583 : G m₁ ≤ g₂ := hle 1 20 m₁ (by norm_num)
  have h_le_6823 : m₁ ≤ G m₁ := hle 0 1 m₁ (by norm_num)
  have h_lt_1127 : g₂ ≤ G g₂ := hle 0 1 g₂ (by norm_num)
  have h_le_413 : G g₂ ≤ g' := by omega
  have h_le_2233 : g' ≤ G g' := hle 0 1 g' (by norm_num)
  have continuous_matrix_eq : ∀ b, 1 ≤ G b := fun b => le_trans (Nat.one_le_pow _ _ (by omega)) (h_loc_21843.2 b)
  have h_le_7161 : 2 ≤ g' := by have := continuous_matrix_eq g₂; omega
  obtain ⟨pp, q, hpq, h_loc_19150⟩ := h_mem_412 g₂ P (height_index_map T₀) f (pair_bound_mono h_le_5583 h_loc_24806) h_loc_11055 fun i => hQf (J i)
  have h_le_1504 : Fintype.card B ≤ g' := by
    rw [Fintype.card_coe]; exact h_le_2768.trans (h_lt_1127.trans h_le_413)
  obtain ⟨h_arg_6858, h_arg_7924, h_le_5518⟩ := h_mem_1663 g' P (height_index_map T₀) B (fun β => β.1)
    (pair_bound_mono (h_le_5583.trans (h_lt_1127.trans h_le_413)) h_loc_24806) h_loc_16134 h_le_1504
    (fun β i => quot_of_size_mono (by omega) ((hB β.1 β.2).1 i)) fun β => (hB β.1 β.2).2
  let E : FinitelyIndexedField := { K := P.K, τ := Fin T₀.card, y := P.x ∘ height_index_map T₀, indep := h_loc_24806.2.1 }
  set g₃ := G^[4] g' with h_arg_11185
  set 𝒢 : Finset P.K := h_arg_6858 ∪ h_arg_7143 ∪ Finset.univ.image f ∪ {(f 0)⁻¹} with h_arg_1310
  have eq_zero_of_rat_mul_integral : f 0 ≠ 0 := h_loc_16021
  have h_loc_20058 : Field.subgroup_growth_condition g₃ E.y 𝒢 := by
    have h_le_6157 : G g' ≤ g₃ := hle 1 4 g' (by norm_num)
    refine ⟨?_, ?_⟩
    · have hc1 : 𝒢.card ≤ ((h_arg_6858.card + h_arg_7143.card) + (Finset.univ.image f).card) + 1 := by
        refine (Finset.card_union_le _ _).trans ?_
        rw [Finset.card_singleton]
        refine Nat.add_le_add_right ((Finset.card_union_le _ _).trans
          (Nat.add_le_add_right (Finset.card_union_le _ _) _)) _
      have hi : (Finset.univ.image f).card ≤ T₀.card + 1 := Finset.card_image_le.trans (by simp)
      have h_le_328 : T₀.card ≤ Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) :=
        Finset.card_le_univ T₀
      have ha : h_arg_6858.card ≤ G^[1] g' := h_arg_7924.1
      have hb : h_arg_7143.card ≤ G^[1] g' := h_arg_4117.1.trans (h_lt_1127.trans (h_le_413.trans h_le_2233))
      have hc : (Finset.univ.image f).card ≤ G^[2] g' :=
        hi.trans ((by omega : T₀.card + 1 ≤ g₂).trans (h_lt_1127.trans (h_le_413.trans (h_le_2233.trans (hle 1 2 g' (by norm_num))))))
      have s1 := (h_arg_3746 1 g' _ _ ha hb).1
      have s2 := (h_arg_3746 2 g' _ _ s1 hc).1
      have h3 : 1 ≤ G^[3] g' := by
        have := continuous_matrix_eq (G^[2] g'); rwa [← Function.iterate_succ_apply' G] at this
      have mul_vec_eq_zero_of_det_ne_zero := (h_arg_3746 3 g' _ _ s2 h3).1
      exact hc1.trans mul_vec_eq_zero_of_det_ne_zero
    · intro t ht
      rw [h_arg_1310] at ht
      rcases Finset.mem_union.1 ht with ht | ht
      · rcases Finset.mem_union.1 ht with ht | ht
        · rcases Finset.mem_union.1 ht with ht | ht
          · exact alg_of_size_mono_2 h_le_6157 (h_arg_7924.2 t ht)
          · exact alg_of_size_mono_2 ((h_lt_1127.trans (h_le_413.trans h_le_2233)).trans h_le_6157) (h_arg_4117.2 t ht)
        · obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
          exact alg_of_size_mono_2 ((h_lt_1127.trans (h_le_413.trans h_le_2233)).trans h_le_6157) (h_finite_2 (J s))
      · rw [Finset.mem_singleton.1 ht]
        have h := ((hL.1 E g₂ (f 0) (f 0) (h_finite_2 (J 0)) (h_finite_2 (J 0))).2.2.2.1)
        exact alg_of_size_mono_2 ((h_le_413.trans h_le_2233).trans h_le_6157) h
  have extended_function_family : E.Inv_100 g₃ P.x := by
    have h_le_2697 : m₁ ≤ g₃ := (hle 0 1 m₁ (by norm_num)).trans (h_le_5583.trans (h_lt_1127.trans (h_le_413.trans
      (hle 0 4 g' (by norm_num)))))
    have lift_compatibility_1 : G m₁ ≤ g₃ := h_le_5583.trans (h_lt_1127.trans (h_le_413.trans (hle 0 4 g' (by norm_num))))
    refine ⟨?_, ?_, fun l => alg_of_size_mono_2 lift_compatibility_1 (h_loc_24806.2.2.1 l)⟩
    · show Fintype.card (Fin T₀.card) ≤ g₃
      rw [Fintype.card_fin]
      exact (Finset.card_le_univ T₀).trans ((by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕
        (Fin N × Fin (S.r + 1)))) ≤ m₁).trans h_le_2697)
    · show Fintype.card (Fin (Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1)) ≤ g₃
      rw [Fintype.card_fin]
      exact (by omega : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) + 1 ≤ m₁).trans h_le_2697
  obtain ⟨h₁, hb₁, h_arg_13242, exists_ad_nilpotent_eigenvector_of_row_pairings⟩ := h_loc_19122 E g₃ (Fin (P.M + 1)) P.x 𝒢 extended_function_family P.integral_comparison_eq h_loc_20058
  obtain ⟨h_loc_10924, hQb, h_arg_6886, h_loc_19724⟩ := exists_bounded_exceptional_polynomial h_loc_21843 (G g') (Fin T₀.card)
  set h' : MvPolynomial (Fin (P.M + 1)) ℤ :=
    h₁ * (if q = 0 then 1 else pp 0) * rename (τ := Fin (P.M + 1)) (height_index_map T₀) h_loc_10924
    with h_arg_5729
  refine ⟨bind₁ (one_or_variable_of_coordinate W) h', ?_, ?_, ?_⟩
  ·
    have it : ∀ i j, G^[i] (G^[j] m) = G^[i + j] m := fun i j => (Function.iterate_add_apply G i j m).symm
    have h_loc_4472 : g₂ = G^[21] m := it 20 1
    have h_loc_6047 : G g₂ = G^[22] m := by rw [h_loc_4472, ← Function.iterate_succ_apply' G]
    have h_le_6714 : g' ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_arg_3746 22 m (G g₂) (G g₂) h_loc_6047.le h_loc_6047.le).1
      rw [h_arg_9642]; omega
    have h_le_2188 : G g' ≤ G^[24] m := (h_arg_3746 23 m g' g' h_le_6714 h_le_6714).2.2.2.2.2
    have h_le_5485 : g₃ ≤ G^[27] m := (hmono 4 4 _ _ le_rfl h_le_6714).trans (it 4 23).le
    have h_le_4460 : G g₃ ≤ G^[28] m := (h_arg_3746 27 m g₃ g₃ h_le_5485 h_le_5485).2.2.2.2.2
    have commute_adjoin_of_commute_pow : Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ≤ G^[24] m :=
      hcard.trans (hle 0 24 m (by norm_num))
    have h_mem_608 : G^[3] (G g' + Fintype.card (Fin T₀.card)) ≤ G^[28] m := by
      have hc : Fintype.card (Fin T₀.card) ≤ G^[24] m := by
        rw [Fintype.card_fin]; exact (Finset.card_le_univ T₀).trans commute_adjoin_of_commute_pow
      have := (h_arg_3746 24 m _ _ h_le_2188 hc).1
      exact (hmono 3 3 _ _ le_rfl this).trans (it 3 25).le
    have hpp : G g₂ ≤ G^[28] m := h_loc_6047.le.trans (hle 22 28 m (by norm_num))
    have hb1 : Bounded_1 (G^[28] m) h₁ := (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ h₁ h₁).1 h_le_4460 hb₁
    have hb2 : Bounded_1 (G^[28] m) (if q = 0 then 1 else pp 0) := by
      split_ifs
      · have h1 := (bombieri_lang_height_conjecture_holds_1 (Fin (P.M + 1)) ℤ (G^[28] m) 0 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        simpa using h1
      · exact (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ (pp 0) (pp 0)).1 hpp (hpq 0).1
    have h_mem_2364 : Bounded_1 (G^[28] m) (rename (τ := Fin (P.M + 1)) (height_index_map T₀) h_loc_10924) :=
      (bombieri_lang_height_conjecture_holds_1 _ _ _ 0 h_loc_10924 h_loc_10924).2.2.2.2.2.2.2.2.2.1 ((bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ h_loc_10924 h_loc_10924).1 h_mem_608 hQb) _
    have height_bound_prod : Bounded_1 (G^[28] m + G^[28] m + G^[28] m) h' :=
      (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ _ _).2.2.2.2.2.2.1 ((bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ _ _).2.2.2.2.2.2.1 hb1 hb2) h_mem_2364
    have hcp : ∀ b, Bounded_1 1 (one_or_variable_of_coordinate W b) := by
      intro b
      induction b using Fin.cases with
      | zero =>
        have h1 := (bombieri_lang_height_conjecture_holds_1 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
          (by norm_num)
        simpa [one_or_variable_of_coordinate] using h1
      | succ b =>
        simp only [one_or_variable_of_coordinate, Fin.cons_succ]
        split_ifs
        · have h1 := (bombieri_lang_height_conjecture_holds_1 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.2.1 1
            (by norm_num)
          simpa using h1
        · exact (bombieri_lang_height_conjecture_holds_1 (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) ℤ 1 0 0 0).2.2.1 _
    have h_loc_8391 := (bombieri_lang_height_conjecture_holds_1 _ _ _ 1 h' h').2.2.2.2.2.2.2.2.2.2.2.1 height_bound_prod (one_or_variable_of_coordinate W) hcp
    refine (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ (bind₁ (one_or_variable_of_coordinate W) h') (bind₁ (one_or_variable_of_coordinate W) h')).1 ?_ h_loc_8391
    have s1 := (h_arg_3746 28 m _ _ le_rfl le_rfl).1
    have s2 := (h_arg_3746 29 m _ _ s1 (hle 28 29 m (by norm_num))).1
    have mul_vec_eq_zero_of_det_ne_zero := (h_arg_3746 30 m _ _ s2 s2).1
    rw [mul_one]
    exact mul_vec_eq_zero_of_det_ne_zero.trans (hle 31 90 m (by norm_num))
  ·
    have hxW : aeval P.x h' ≠ 0 := by
      simp only [h_arg_5729, map_mul]
      refine mul_ne_zero (mul_ne_zero h_arg_13242 ?_) ?_
      · split_ifs with hq
        · simp
        · rw [← (hpq 0).2]; exact mul_ne_zero hq eq_zero_of_rat_mul_integral
      · exact fun h0 => h_loc_19724 (P.x ∘ height_index_map T₀) h_loc_24806.2.1 ((aeval_rename _ _ _).symm.trans h0)
    exact fun h0 => hxW (Subtype.ext ((aeval_generator_coe W h').symm.trans h0))
  · intro F _ _ x hx hxh T hTi
    set x' : Fin (P.M + 1) → F := padded_nonzero_weight_coordinates W x with h_arg_9439
    have hspec : Specialises_1 P.x x' := fun Q hQ => by
      have h1 : aeval W (bind₁ (one_or_variable_of_coordinate W) Q) = 0 :=
        (aeval_generator_coe W Q).trans (by rw [show (aeval (exists_embedding_tensor_retraction W) Q : gen W) = 0 from hQ]; rfl)
      exact (aeval_bind_indexed_relation W x Q).symm.trans (hx _ h1)
    replace hxh : aeval x' h' ≠ 0 := fun h0 => hxh ((aeval_bind_indexed_relation W x h').trans h0)
    simp only [h_arg_5729, map_mul] at hxh
    have h_le_3732 : aeval x' h₁ ≠ 0 := left_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_loc_110 : aeval x' (if q = 0 then 1 else pp 0) ≠ 0 := right_ne_zero_of_mul (left_ne_zero_of_mul hxh)
    have h_loc_8368 : aeval x' (rename (τ := Fin (P.M + 1)) (height_index_map T₀) h_loc_10924) ≠ 0 := right_ne_zero_of_mul hxh
    obtain ⟨z, h_loc_22566, hzx⟩ := exists_ad_nilpotent_eigenvector_of_row_pairings F x' hspec h_le_3732
    have h_analytic_18 : ∀ l, P.x l ∈ z.A := fun l => (hzx l).1
    have h_loc_612 : (fun i => z.val (P.x i)) = x' := funext fun l => (hzx l).2
    have h_loc_370 : ¬ Exceptional_1 (G g') (x' ∘ height_index_map T₀) :=
      h_arg_6886 (x' ∘ height_index_map T₀) fun h0 => h_loc_8368 ((aeval_rename _ _ _).trans h0)
    have h_loc_16384 : ∀ e ≤ G g', ¬ Exceptional_1 e (x' ∘ height_index_map T₀) := fun e he ⟨H, h_ne_zero_173, h_loc_24104, h_loc_19150⟩ =>
      h_loc_370 ⟨H, h_ne_zero_173, (bombieri_lang_height_conjecture_holds_1 _ ℤ _ _ H H).1 he h_loc_24104, h_loc_19150⟩
    have h_loc_16434 : (fun i => z.val (P.x (height_index_map T₀ i))) = x' ∘ height_index_map T₀ := funext fun i => (hzx _).2
    have h_loc_18388 : ¬ Exceptional_1 (G g') (fun i => z.val (P.x (height_index_map T₀ i))) := by
      have e : (fun i => z.val (P.x (height_index_map T₀ i))) = x' ∘ height_index_map T₀ := funext fun i => (hzx _).2
      rw [e]; exact h_loc_370
    have h_loc_6463 := (h_le_5518 F z fun t ht => h_loc_22566 t (by
      rw [h_arg_1310]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _ ht)))).resolve_left h_loc_18388
    have h_loc_20904 := (h_loc_19150 F x' hspec).resolve_left (h_loc_16384 _ (hmono 1 1 _ _ le_rfl (h_lt_1127.trans h_le_413)))
    have hfA : ∀ s, f s ∈ z.A := fun s => h_loc_22566 _ (by
      rw [h_arg_1310]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem f (Finset.mem_univ s))))
    have h_mem_845 : f 0 ∈ z.A := hfA 0
    have h_mem_435 : (f 0)⁻¹ ∈ z.A := h_loc_22566 _ (by rw [h_arg_1310]; exact Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have h_ne_zero_426 : z.val (f 0) ≠ 0 := (place_normalization_condition.map_inv_of_mem z h_mem_845 h_mem_435 eq_zero_of_rat_mul_integral).1
    have hint : ∀ v ∉ T, ∃ j, finite_place_coordinate_condition_1 S.ω.Λ v fun l => z.val (exi_109 S θ lam y j l) := by
      intro v wed_100
      obtain ⟨j, hj⟩ := hTi v wed_100
      refine ⟨j, ?_⟩
      convert hj using 2 with l
      by_cases h_ne_zero_699 : W (some (.inr (j, l))) = 0
      · have hp0 : exi_109 S θ lam y j l = 0 := Subtype.ext h_ne_zero_699
        have hx0 := hx (X (some (.inr (j, l)))) (by simpa [aeval_X] using h_ne_zero_699)
        rw [aeval_X] at hx0
        rw [hp0, hx0]
        exact point_val_zero_2 z
      · set b := (Fintype.equivFin (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) (some (.inr (j, l)))).succ
        have hpx : exi_109 S θ lam y j l = exists_embedding_tensor_retraction W b := Subtype.ext (by simp [b, exists_embedding_tensor_retraction, extend_finite_family, indexed_coordinate, h_ne_zero_699]; rfl)
        have wed_100 : z.val (exi_109 S θ lam y j l) = x' b := by rw [hpx]; exact (hzx b).2
        rw [wed_100]
        simp [h_arg_9439, b, padded_nonzero_weight_coordinates, h_ne_zero_699]
    obtain ⟨a, b, h_loc_6203⟩ := h_loc_5752 F z (fun t ht => h_loc_22566 t (by
      rw [h_arg_1310]; exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ ht)))) h_analytic_18 ⟨0, h_ne_zero_426⟩ T hint
    have h_le_1697 : logHeight x' ≤ G g₂ * (finrank ℚ F + logHeight fun s : Fin (T₀.card + 1) => aeval x' (pp s)) := h_loc_20904
    have h_loc_2874 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ logHeight fun s => z.val (f s) := by
      by_cases hq : q = 0
      · have h0 : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) = 0 := funext fun s =>
          hspec _ (by rw [← (hpq s).2, hq, zero_mul])
        rw [h0, logHeight_zero]
        exact logHeight_nonneg _
      · have hp0 : aeval x' (pp 0) ≠ 0 := by simpa [hq] using h_loc_110
        have hrel : ∀ s, aeval x' (pp s) * z.val (f 0) = aeval x' (pp 0) * z.val (f s) := by
          intro s
          have hK : aeval P.x (pp s) * f 0 = aeval P.x (pp 0) * f s := by
            have e1 : q * f s = aeval P.x (pp s) := (hpq s).2
            have e2 : q * f 0 = aeval P.x (pp 0) := (hpq 0).2
            rw [← e1, ← e2, mul_right_comm]
          have h1 := aeval_mem_and_residue z P.x h_analytic_18 (pp s)
          have h2 := aeval_mem_and_residue z P.x h_analytic_18 (pp 0)
          rw [h_loc_612] at h1 h2
          have h3 := congrArg z.val hK
          rw [z.residue_congr_mul h1.1 h_mem_845, z.residue_congr_mul h2.1 (hfA s), h1.2, h2.2] at h3
          exact h3
        have eval2_smul_of_is_homogeneous : (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) =
            (aeval x' (pp 0) / z.val (f 0)) • fun s => z.val (f s) := by
          funext s
          simp only [Pi.smul_apply, smul_eq_mul]
          field_simp
          linear_combination hrel s
        rw [eval2_smul_of_is_homogeneous, logHeight_smul_eq_logHeight _ (div_ne_zero hp0 h_ne_zero_426)]
    have h_loc_5286 : adelic_height (fun β : B => z.val ((pair_of_derivation_basis W aev_100).der_117 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b ≤
        1 / ((g' : ℝ) + 1) * logHeight x' + G (g' + finrank ℚ F) * (1 + Real.log |(discr F : ℝ)|) := by
      have := h_loc_6463 a b
      rw [h_loc_612] at this
      exact_mod_cast this
    set Hx := logHeight x'
    set transform_lift_condition_1 := logHeight fun s => z.val (f s)
    set DifferentialGeneratingSystem := adelic_height (fun β : B => z.val ((pair_of_derivation_basis W aev_100).der_117 (β : Fin T₀.card → gen W)))
        (fun β i => z.val ((β : Fin T₀.card → gen W) i)) a b
    set ST := ∑ v ∈ T, Real.log (Ideal.absNorm v.maximalIdeal.asIdeal)
    set D := 1 + Real.log |(discr F : ℝ)|
    set A : ℝ := ((G g₂ : ℕ) : ℝ) with h_arg_14139
    set c1 : ℝ := ((G^[20] (m₁ + finrank ℚ F) : ℕ) : ℝ) with h_arg_6306
    set c2 : ℝ := ((G (g' + finrank ℚ F) : ℕ) : ℝ) with h_arg_7606
    set d : ℝ := ((finrank ℚ F : ℕ) : ℝ) with h_arg_3825
    have h_le_2061 : Hx ≤ A * (d + logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s))) := h_le_1697
    have h_loc_20392 : logHeight (fun s : Fin (T₀.card + 1) => aeval x' (pp s)) ≤ transform_lift_condition_1 := h_loc_2874
    have h_le_6220 : transform_lift_condition_1 ≤ DifferentialGeneratingSystem + ST + c1 := h_loc_6203
    have h_le_5263 : DifferentialGeneratingSystem ≤ 1 / ((g' : ℝ) + 1) * Hx + c2 * D := h_loc_5286
    have h_ne_zero_861 : 0 ≤ A := Nat.cast_nonneg _
    have h_le_6281 : 0 ≤ Hx := logHeight_nonneg _
    have h_le_1008 : 0 ≤ ST := Finset.sum_nonneg fun v _ => Real.log_natCast_nonneg _
    have hD1 : 1 ≤ D := by
      have h1 : (1 : ℝ) ≤ |(discr F : ℝ)| := by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)
      linarith [Real.log_nonneg h1]
    have has_matrix_derivative_at_ratio : 0 ≤ d := Nat.cast_nonneg _
    have h_le_4032 : 0 ≤ c1 := Nat.cast_nonneg _
    have h_loc_14917 : 0 ≤ c2 := Nat.cast_nonneg _
    have h_mem_2327 : (g' : ℝ) = 2 * A := by simp [h_arg_9642, A]
    have hAε : A * (1 / ((g' : ℝ) + 1)) ≤ 1 / 2 := by
      rw [h_mem_2327, mul_one_div, div_le_iff₀ (by positivity)]; linarith
    have h1 : Hx ≤ A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) :=
      h_le_2061.trans (mul_le_mul_of_nonneg_left (by linarith [h_loc_20392, h_le_6220, h_le_5263]) h_ne_zero_861)
    have h2 : A * (1 / ((g' : ℝ) + 1) * Hx) ≤ 1 / 2 * Hx := by
      rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hAε h_le_6281
    have h_loc_17913 : Hx ≤ 2 * A * (d + c2 * D + ST + c1) := by
      have : A * (d + (1 / ((g' : ℝ) + 1) * Hx + c2 * D + ST + c1)) =
        A * (1 / ((g' : ℝ) + 1) * Hx) + A * (d + c2 * D + ST + c1) := by ring
      nlinarith
    have h_loc_18213 : ∀ i, logHeight₁ (x i) ≤ Hx := by
      intro i
      by_cases h_ne_zero_699 : W i = 0
      · have hx0 := hx (X i) (by simpa [aeval_X] using h_ne_zero_699)
        rw [aeval_X] at hx0
        rw [hx0, logHeight₁_zero]
        exact h_le_6281
      · have h := PolynomialFieldExtensions.coordinate_height_le_affine_height (fun b => if W ((Fintype.equivFin _).symm b) = 0 then 1
          else x ((Fintype.equivFin _).symm b)) (Fintype.equivFin _ i)
        simp only [Equiv.symm_apply_apply, h_ne_zero_699, if_false] at h
        exact h
    set K := Fintype.card (Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1)))) with h_loc_10744
    have hsum : ∑ i, logHeight₁ (x i) ≤ K * Hx := by
      calc ∑ i, logHeight₁ (x i) ≤ ∑ _i : Option ((Fin p × Fin S.ω.g) ⊕ (Fin N × Fin (S.r + 1))), Hx :=
            Finset.sum_le_sum fun i _ => h_loc_18213 i
        _ = K * Hx := by rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
    have h_loc_6047 : G g₂ = G^[22] m := by
      have e1 : g₂ = G^[21] m := (Function.iterate_add_apply G 20 1 m).symm
      rw [e1, ← Function.iterate_succ_apply' G]
    have h_le_1022 : 2 * G g₂ ≤ G^[23] m := by
      have h : G g₂ + G g₂ ≤ G^[23] m := (h_arg_3746 22 m _ _ h_loc_6047.le h_loc_6047.le).1
      omega
    have h_le_6180 : K ≤ G^[23] m := hcard.trans (hle 0 23 m (by norm_num))
    have h_le_5320 : K * (2 * G g₂) ≤ G^[24] m := (h_arg_3746 23 m _ _ h_le_6180 h_le_1022).2.1
    have valuation_eq_one_of_not_dvd_2 : K * (2 * G g₂) ≤ G^[90] m := h_le_5320.trans (hle 24 90 m (by norm_num))
    have h_le_4996 : K * (2 * G g₂) * (finrank ℚ F + G (g' + finrank ℚ F) + G^[20] (m₁ + finrank ℚ F)) ≤
        G^[90] (m + finrank ℚ F) := by
      set map_polynomial_family_comp := m + finrank ℚ F with h_ne_zero_1195
      have hmb : m ≤ map_polynomial_family_comp := by rw [h_ne_zero_1195]; exact Nat.le_add_right _ _
      have h_le_3358 : finrank ℚ F ≤ map_polynomial_family_comp := by rw [h_ne_zero_1195]; exact Nat.le_add_left _ _
      have scaled_corrections_mem_valuation_subring : K * (2 * G g₂) ≤ G^[24] map_polynomial_family_comp := h_le_5320.trans (hmono 24 24 m map_polynomial_family_comp le_rfl hmb)
      have h_le_7494 : g' ≤ G^[23] map_polynomial_family_comp := (by rw [h_arg_9642]; exact h_le_1022 : g' ≤ G^[23] m).trans (hmono 23 23 m map_polynomial_family_comp le_rfl hmb)
      have hdb : ∀ i, finrank ℚ F ≤ G^[i] map_polynomial_family_comp := fun i => hmono 0 i _ _ (Nat.zero_le _) h_le_3358
      have s := (h_arg_3746 23 map_polynomial_family_comp _ _ h_le_7494 (hdb 23)).1
      have h_le_2934 : G (g' + finrank ℚ F) ≤ G^[25] map_polynomial_family_comp := (h_arg_3746 24 map_polynomial_family_comp _ _ s s).2.2.2.2.2
      have h_le_3733 : m₁ ≤ G^[1] map_polynomial_family_comp := hmono 1 1 m map_polynomial_family_comp le_rfl hmb
      have s' := (h_arg_3746 1 map_polynomial_family_comp _ _ h_le_3733 (hdb 1)).1
      have h_le_6236 : G^[20] (m₁ + finrank ℚ F) ≤ G^[22] map_polynomial_family_comp :=
        (hmono 20 20 _ _ le_rfl s').trans (Function.iterate_add_apply G 20 2 map_polynomial_family_comp).symm.le
      have t1 := (h_arg_3746 25 map_polynomial_family_comp _ _ (hdb 25) h_le_2934).1
      have t2 := (h_arg_3746 26 map_polynomial_family_comp _ _ t1 (h_le_6236.trans (hle 22 26 map_polynomial_family_comp (by norm_num)))).1
      have matrix_submodule_bound_combined := (h_arg_3746 27 map_polynomial_family_comp _ _ (scaled_corrections_mem_valuation_subring.trans (hle 24 27 map_polynomial_family_comp (by norm_num))) t2).2.1
      exact matrix_submodule_bound_combined.trans (hle 28 90 map_polynomial_family_comp (by norm_num))
    have r1 : (K : ℝ) * (2 * A) ≤ G^[90] m := by rw [h_arg_14139]; exact_mod_cast valuation_eq_one_of_not_dvd_2
    have r2 : (K : ℝ) * (2 * A) * (d + c2 + c1) ≤ G^[90] (m + finrank ℚ F) := by
      rw [h_arg_14139, h_arg_6306, h_arg_7606, h_arg_3825]; exact_mod_cast h_le_4996
    have hK0 : (0 : ℝ) ≤ K * (2 * A) := by positivity
    calc ∑ i, logHeight₁ (x i) ≤ K * Hx := hsum
      _ ≤ K * (2 * A * (d + c2 * D + ST + c1)) := mul_le_mul_of_nonneg_left h_loc_17913 (Nat.cast_nonneg _)
      _ = (K * (2 * A)) * ST + (K * (2 * A)) * (d + c2 * D + c1) := by ring
      _ ≤ G^[90] m * ST + G^[90] (m + finrank ℚ F) * D := by
        have e1 : (K * (2 * A)) * ST ≤ G^[90] m * ST := mul_le_mul_of_nonneg_right r1 h_le_1008
        have e2 : d + c2 * D + c1 ≤ (d + c2 + c1) * D := by
          have hnn : 0 ≤ (d + c1) * (D - 1) := mul_nonneg (add_nonneg has_matrix_derivative_at_ratio h_le_4032) (sub_nonneg.2 hD1)
          have local_valuation_transfer_of_variable_family : d + c2 * D + c1 = (d + c2 + c1) * D - (d + c1) * (D - 1) := by ring
          rw [local_valuation_transfer_of_variable_family]; linarith
        have spe_100 : (K * (2 * A)) * (d + c2 * D + c1) ≤ (K * (2 * A)) * ((d + c2 + c1) * D) :=
          mul_le_mul_of_nonneg_left e2 hK0
        have finite_prime_condition_of_max_valuation_diff : (K * (2 * A)) * ((d + c2 + c1) * D) ≤ G^[90] (m + finrank ℚ F) * D := by
          rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right r2 (by linarith)
        linarith

end Corollaries_1.LogCotangent_1.number_field_valuation_condition_17
