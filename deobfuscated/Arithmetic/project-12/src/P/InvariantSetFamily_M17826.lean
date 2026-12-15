import P.SeparatingFormFamily_M03032

noncomputable section

namespace w_arith.LevelSeven_1.ExplicitInequalities_1

open w_arith.PolyValuations w_arith.BaseValGeom
open Classical MvPolynomial IntermediateField NumberField Height Module

namespace exists_ring_model_of_galois_rat_func

theorem exists_constant_preimage_1 (K L : Type) [Field K] [IsAlgClosed K] [Field L] [Algebra K L] (x : L)
    (hx : IsAlgebraic K x) : ∃ c : K, algebraMap K L c = x := by
  have hi : IsIntegral K x := hx.isIntegral
  have hd : (minpoly K x).degree = 1 :=
    IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hi)
  have hn : (minpoly K x).natDegree = 1 := Polynomial.natDegree_eq_of_degree_eq_some hd
  obtain ⟨c, hc⟩ := minpoly.natDegree_eq_one_iff.mp hn
  exact ⟨c, hc⟩

theorem curve_function_field_extension (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F]
    [Algebra F L] [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L] (hF : IsCurveFunctionField K F) :
    IsCurveFunctionField K L := by
  refine ⟨?_, fun x hx => exists_constant_preimage_1 K L x hx⟩
  obtain ⟨⟨t, trace_bound_of_entry_bounds, hfin⟩, -⟩ := hF
  set φ : F →ₐ[K] L := IsScalarTower.toAlgHom K F L with hφ
  have hinj : Function.Injective (algebraMap F L) := (algebraMap F L).injective
  refine ⟨algebraMap F L t, (transcendental_algebraMap_iff hinj).mpr trace_bound_of_entry_bounds, ?_⟩
  have is_unit_of_matrix_base_change : IntermediateField.map φ K⟮t⟯ = K⟮algebraMap F L t⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
    rfl
  have hmem : ∀ y : K⟮t⟯, φ (y : F) ∈ K⟮algebraMap F L t⟯ := by
    intro y
    rw [← is_unit_of_matrix_base_change]
    exact (IntermediateField.mem_map _).mpr ⟨y, y.2, rfl⟩
  let e : K⟮t⟯ →+* K⟮algebraMap F L t⟯ :=
    { toFun := fun y => ⟨φ (y : F), hmem y⟩
      map_one' := by ext; simp
      map_mul' := fun y z => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun y z => by ext; simp }
  let _ : Algebra K⟮t⟯ K⟮algebraMap F L t⟯ := e.toAlgebra
  have _ : IsScalarTower K⟮t⟯ K⟮algebraMap F L t⟯ L :=
    IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have _ : Module.Finite K⟮t⟯ L := Module.Finite.trans F L
  exact Module.Finite.of_restrictScalars_finite K⟮t⟯ K⟮algebraMap F L t⟯ L

theorem exists_finite_extension_tuple (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (w : Fin 4 → F) :
    ∃ (L : Type) (_ : Field L) (_ : Algebra F L) (_ : Algebra K L) (_ : IsScalarTower K F L) (a : Fin 4 → L),
      FiniteDimensional F L ∧ Algebra.adjoin F (Set.range a) = ⊤ ∧ (∀ i, a i ^ 8 = algebraMap F L (w i)) ∧
        IsCurveFunctionField K L := by
  classical
  have hr : ∀ i, ∃ z : AlgebraicClosure F, z ^ 8 = algebraMap F (AlgebraicClosure F) (w i) :=
    fun i => IsAlgClosed.exists_pow_nat_eq _ (by norm_num)
  choose r hr using hr
  let E : IntermediateField F (AlgebraicClosure F) := IntermediateField.adjoin F (Set.range r)
  have hint : ∀ x ∈ Set.range r, IsIntegral F x := fun x _ => Algebra.IsIntegral.isIntegral x
  have : FiniteDimensional F E := IntermediateField.finiteDimensional_adjoin hint
  let a : Fin 4 → E := fun i => ⟨r i, IntermediateField.subset_adjoin F _ ⟨i, rfl⟩⟩
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, a, inferInstance, ?_,
    fun i => Subtype.ext (hr i), curve_function_field_extension K F E hF⟩
  apply Subalgebra.map_injective (f := E.val) Subtype.val_injective
  rw [AlgHom.map_adjoin, ← Set.range_comp, Algebra.map_top, IntermediateField.range_val]
  have hra : (E.val ∘ a) = r := rfl
  rw [hra]
  exact (IntermediateField.adjoin_toSubalgebra_of_isAlgebraic
    (fun x hx => (hint x hx).isAlgebraic)).symm

theorem place_scalar_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (wed_100 : Place_1 K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := by
    rw [Ne, Valuation.zero_iff, map_eq_zero_iff _ (algebraMap K F).injective]
    exact hc
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp h0
  have hl := wed_100.1 (algebraMap K F c)
  have ho := wed_100.2 c
  rw [← hx] at hl ho ⊢
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl ho
  rw [← WithZero.coe_one, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  ext
  · simpa using hl
  · simpa using ho

theorem exists_nonzero_small_element_1 {F : Type} [Field F] {v : Valuation F Γ} (ht : ∃ t, sum_109 (v t) ≠ 0) :
    ∃ s : F, s ≠ 0 ∧ v s < 1 := by
  obtain ⟨t, ht⟩ := ht
  have exc_101 : t ≠ 0 := by
    rintro rfl
    simp [sum_109] at ht
  have h1 : v t ≠ 1 := by
    intro h
    rw [h] at ht
    simp [sum_109] at ht
    exact ht rfl
  rcases lt_or_gt_of_ne h1 with h | h
  · exact ⟨t, exc_101, h⟩
  · refine ⟨t⁻¹, inv_ne_zero exc_101, ?_⟩
    rw [map_inv₀]
    exact inv_lt_one_of_one_lt₀ h

theorem curve_trdeg_eq_one {K F : Type} [Field K] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F) :
    Algebra.trdeg K F = 1 := by
  obtain ⟨⟨t0, trace_bound_of_entry_bounds, hfin⟩, -⟩ := hF
  have hind : AlgebraicIndependent K (fun _ : Unit => t0) :=
    algebraicIndependent_unique_type_iff.mpr trace_bound_of_entry_bounds
  have halg : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range fun _ : Unit => t0)) F := by
    rw [Set.range_const, ← IntermediateField.isAlgebraic_adjoin_iff_top]
    exact Algebra.IsAlgebraic.of_finite _ _
  have hb := hind.isTranscendenceBasis_iff_isAlgebraic.mpr halg
  have := hb.cardinalMk_eq_trdeg
  simpa using this.symm

theorem valuation_le_one_of_integral_5 {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (wed_100 : Place_1 K v) (g : F) (hg : v g ≤ 1) (x : F)
    (hx : x ∈ Algebra.adjoin K (Set.range fun _ : Unit => g)) : v x ≤ 1 := by
  induction hx using Algebra.adjoin_induction with
  | mem x h =>
    obtain ⟨_, rfl⟩ := h
    exact hg
  | algebraMap c =>
    by_cases hc : c = 0
    · simp [hc]
    · exact (place_scalar_eq_one wed_100 c hc).le
  | add x y _ _ hx hy => exact (v.map_add x y).trans (max_le hx hy)
  | mul x y _ _ hx hy =>
    rw [map_mul]
    exact mul_le_one' hx hy

theorem valuation_aeval_le_one {K F : Type} [Field K] [Field F] [Algebra K F] {v : Valuation F Γ}
    (wed_100 : Place_1 K v) (g : F) (hg : v g ≤ 1) (s : F) (hs : v s ≤ 1)
    (r : Polynomial (Algebra.adjoin K (Set.range fun _ : Unit => g))) :
    v (Polynomial.aeval s r) ≤ 1 := by
  rw [Polynomial.aeval_eq_sum_range]
  apply v.map_sum_le
  intro i _
  rw [Algebra.smul_def, map_mul, map_pow]
  exact mul_le_one' (valuation_le_one_of_integral_5 wed_100 g hg _ (r.coeff i).2) (pow_le_one' hs i)

theorem exists_residue_constant (K F : Type) [Field K] [IsAlgClosed K] [Field F] [Algebra K F] (hF : IsCurveFunctionField K F)
    (v : Valuation F Γ) (wed_100 : Place_1 K v) (ht : ∃ t, sum_109 (v t) ≠ 0) (g : F) (hg : v g ≤ 1) :
    ∃ c : K, v (g - algebraMap K F c) < 1 := by
  classical
  by_cases hgt : Transcendental K g
  swap
  · obtain ⟨c, hc⟩ := hF.2 g (not_not.mp hgt)
    exact ⟨c, by simp [hc]⟩
  obtain ⟨s, hs0, hs⟩ := exists_nonzero_small_element_1 ht
  have hind : AlgebraicIndependent K (fun _ : Unit => g) :=
    algebraicIndependent_unique_type_iff.mpr hgt
  have hb : IsTranscendenceBasis K (fun _ : Unit => g) :=
    hind.isTranscendenceBasis_of_trdeg_le_of_finite (by rw [curve_trdeg_eq_one hF]; simp)
  have := hb.isAlgebraic
  obtain ⟨p, hp, hps⟩ :=
    Algebra.IsAlgebraic.isAlgebraic (R := Algebra.adjoin K (Set.range fun _ : Unit => g)) s
  obtain ⟨q, hpq, hq⟩ := Polynomial.exists_eq_pow_rootMultiplicity_mul_and_not_dvd p hp 0
  simp only [map_zero, sub_zero] at hpq hq
  rw [Polynomial.X_dvd_iff] at hq
  have hqs : Polynomial.aeval s q = 0 := by
    rw [hpq, map_mul, map_pow, Polynomial.aeval_X] at hps
    exact (mul_eq_zero.mp hps).resolve_left (pow_ne_zero _ hs0)
  have hsplit := Polynomial.divX_mul_X_add q
  have hc0 : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) =
      -(Polynomial.aeval s q.divX * s) := by
    have := congrArg (Polynomial.aeval s) hsplit
    rw [hqs, map_add, map_mul, Polynomial.aeval_X, Polynomial.aeval_C] at this
    rw [eq_neg_iff_add_eq_zero, add_comm]
    simpa using this
  have height_cons_one_le_sum : v ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) < 1 := by
    rw [hc0, Valuation.map_neg, map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (valuation_aeval_le_one wed_100 g hg s hs.le _)) hs
  have hmem : ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) ∈
      Algebra.adjoin K {g} := by simpa [Set.range_const] using (q.coeff 0).2
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hmem
  obtain ⟨R, hR⟩ := hmem
  have hR' : Polynomial.aeval g R =
      ((q.coeff 0 : Algebra.adjoin K (Set.range fun _ : Unit => g)) : F) := hR
  have commuting_matrix_polynomial_relation := (IsAlgClosed.splits R).eq_prod_roots
  have com_102 := congrArg (fun P => v (Polynomial.aeval g P)) commuting_matrix_polynomial_relation
  rw [map_mul, Polynomial.aeval_C, map_multiset_prod, Multiset.map_map, map_mul,
    map_multiset_prod, Multiset.map_map] at com_102
  by_contra hno
  simp only [not_exists, not_lt] at hno
  have hlc : R.leadingCoeff ≠ 0 := by
    intro h0
    rw [Polynomial.leadingCoeff_eq_zero] at h0
    rw [h0, map_zero] at hR'
    apply hq
    ext
    simpa using hR'.symm
  have has_independent_restrictions : 1 ≤ v (Polynomial.aeval g R) := by
    rw [com_102, place_scalar_eq_one wed_100 _ hlc, one_mul]
    apply Multiset.one_le_prod_map
    intro a _
    simpa using hno a
  rw [hR'] at has_independent_restrictions
  exact absurd height_cons_one_le_sum (not_lt.mpr has_independent_restrictions)

def integer_value (a : ℤ) : Γ :=
  ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

theorem number_field_weight_zero : integer_value 0 = 1 := by
  rfl

theorem value_mul_eq_add (a b : ℤ) : integer_value a * integer_value b = integer_value (a + b) := by
  unfold integer_value
  rw [← WithZero.coe_mul, ← ofAdd_add]
  congr 2
  rw [← toLex_add, Prod.mk_add_mk, add_zero]

theorem int_value_le_iff_1 (a b : ℤ) : integer_value a ≤ integer_value b ↔ a ≤ b := by
  unfold integer_value
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem order_integer_embedding_1 (a : ℤ) : sum_109 (integer_value a) = -a := by
  unfold sum_109 integer_value
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem constant_value_weight_eq_zero (a : ℤ) : eta_100 (integer_value a) = 0 := by
  unfold eta_100 integer_value
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp

theorem valuation_eq_integer_embedding {F : Type} [Field F] (v : Valuation F Γ) (wed_100 : ∀ g, eta_100 (v g) = 0) (g : F)
    (hg : g ≠ 0) : v g = integer_value (-sum_109 (v g)) := by
  obtain ⟨x, hx⟩ := WithZero.ne_zero_iff_exists.mp ((Valuation.ne_zero_iff v).mpr hg)
  have h1 := wed_100 g
  rw [← hx] at h1 ⊢
  obtain ⟨r, m, rfl⟩ : ∃ (r : ℝ) (m : ℤ), x = Multiplicative.ofAdd (toLex (r, m)) :=
    ⟨(ofLex (Multiplicative.toAdd x)).1, (ofLex (Multiplicative.toAdd x)).2, by simp⟩
  unfold eta_100 at h1
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe] at h1
  simp only [toAdd_ofAdd, ofLex_toLex] at h1
  subst h1
  unfold sum_109
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  simp [integer_value]

theorem valuation_order_mul {F : Type} [Field F] (v : Valuation F Γ) (wed_100 : ∀ g, eta_100 (v g) = 0)
    (g h : F) (hg : g ≠ 0) (hh : h ≠ 0) : sum_109 (v (g * h)) = sum_109 (v g) + sum_109 (v h) := by
  rw [map_mul]
  conv_lhs => rw [valuation_eq_integer_embedding v wed_100 g hg, valuation_eq_integer_embedding v wed_100 h hh]
  rw [value_mul_eq_add, order_integer_embedding_1]
  ring

theorem valuation_order_one {F : Type} [Field F] (v : Valuation F Γ) : sum_109 (v 1) = 0 := by
  rw [map_one, ← number_field_weight_zero, order_integer_embedding_1, neg_zero]

theorem sum_compl_coordinates_at_zero : sum_109 (0 : Γ) = 0 := by
  unfold sum_109
  rw [dif_pos rfl]

def rescaled_valuation {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ) (wed_100 : ∀ g, eta_100 (v g) = 0)
    (hn : 0 < n) (hd : ∀ g, n ∣ sum_109 (v g)) : Valuation F Γ where
  toFun g := if g = 0 then 0 else integer_value (-(sum_109 (v g) / n))
  map_zero' := if_pos rfl
  map_one' := by
    rw [if_neg one_ne_zero, valuation_order_one, Int.zero_ediv, neg_zero, number_field_weight_zero]
  map_mul' g h := by
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hg, if_neg hh, if_neg (mul_ne_zero hg hh), value_mul_eq_add,
      valuation_order_mul v wed_100 g h hg hh, Int.add_ediv_of_dvd_left (hd g), neg_add]
  map_add_le_max' g h := by
    by_cases hgh : g + h = 0
    · rw [if_pos hgh]
      exact zero_le'
    by_cases hg : g = 0
    · simp [hg]
    by_cases hh : h = 0
    · simp [hh]
    rw [if_neg hgh, if_neg hg, if_neg hh]
    rcases le_max_iff.mp (v.map_add g h) with h1 | h1
    · apply le_max_of_le_left
      rw [valuation_eq_integer_embedding v wed_100 (g + h) hgh] at h1
      rw [valuation_eq_integer_embedding v wed_100 g hg, int_value_le_iff_1] at h1
      rw [int_value_le_iff_1, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)
    · apply le_max_of_le_right
      rw [valuation_eq_integer_embedding v wed_100 (g + h) hgh] at h1
      rw [valuation_eq_integer_embedding v wed_100 h hh, int_value_le_iff_1] at h1
      rw [int_value_le_iff_1, neg_le_neg_iff]
      exact Int.ediv_le_ediv hn (by omega)

theorem normalized_valuation_apply {F : Type} [Field F] (v : Valuation F Γ) (n : ℤ)
    (wed_100 : ∀ g, eta_100 (v g) = 0) (hn : 0 < n) (hd : ∀ g, n ∣ sum_109 (v g)) (g : F) :
    rescaled_valuation v n wed_100 hn hd g = if g = 0 then 0 else integer_value (-(sum_109 (v g) / n)) := rfl

theorem exists_normalized_equivalent_place (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ) (wed_100 : Place_1 K v)
    (ht : ∃ t, sum_109 (v t) ≠ 0) :
    ∃ v' : Valuation F Γ, Place_1 K v' ∧ (∃ t, sum_109 (v' t) = 1) ∧ ∀ g, v' g ≤ 1 ↔ v g ≤ 1 := by
  obtain ⟨t, ht⟩ := ht
  have hv1 := wed_100.1
  let H : AddSubgroup ℤ :=
    { carrier := {m | ∃ g : F, g ≠ 0 ∧ sum_109 (v g) = m}
      zero_mem' := ⟨1, one_ne_zero, valuation_order_one v⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, mul_ne_zero hg hh, valuation_order_mul v hv1 g h hg hh⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, inv_ne_zero hg, ?_⟩
        have := valuation_order_mul v hv1 g g⁻¹ hg (inv_ne_zero hg)
        rw [mul_inv_cancel₀ hg, valuation_order_one v] at this
        omega }
  obtain ⟨a, ha⟩ := Int.subgroup_cyclic H
  have hmem : ∀ m, m ∈ H ↔ a ∣ m := fun m => by
    rw [ha, AddSubgroup.mem_closure_singleton]
    constructor
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k, by rw [smul_eq_mul, mul_comm]⟩
  have exc_101 : t ≠ 0 := by
    rintro rfl
    apply ht
    rw [map_zero, sum_compl_coordinates_at_zero]
  have h_le_1525 : sum_109 (v t) ∈ H := ⟨t, exc_101, rfl⟩
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ht (zero_dvd_iff.mp ((hmem _).mp h_le_1525))
  have hn : 0 < |a| := abs_pos.mpr ha0
  have hd : ∀ g, |a| ∣ sum_109 (v g) := by
    intro g
    by_cases hg : g = 0
    · rw [hg, map_zero, sum_compl_coordinates_at_zero]
      exact dvd_zero _
    · exact (abs_dvd _ _).mpr ((hmem _).mp ⟨g, hg, rfl⟩)
  have h_le_2403 : |a| ∈ H := by
    rcases abs_choice a with h | h <;> rw [h]
    · exact (hmem _).mpr dvd_rfl
    · exact (hmem _).mpr (dvd_neg.mpr dvd_rfl)
  obtain ⟨symmetric_shear_conjugation, hg0, h_ne_zero_260⟩ := h_le_2403
  refine ⟨rescaled_valuation v |a| hv1 hn hd, ⟨?_, ?_⟩, ⟨symmetric_shear_conjugation, ?_⟩, ?_⟩
  · intro g
    rw [normalized_valuation_apply]
    split_ifs
    · unfold eta_100
      rw [dif_pos rfl]
    · exact constant_value_weight_eq_zero _
  · intro c
    rw [normalized_valuation_apply]
    split_ifs
    · exact sum_compl_coordinates_at_zero
    · rw [order_integer_embedding_1, neg_neg, wed_100.2 c, Int.zero_ediv]
  · rw [normalized_valuation_apply, if_neg hg0, order_integer_embedding_1, neg_neg, h_ne_zero_260,
      Int.ediv_self (ne_of_gt hn)]
  · intro g
    rw [normalized_valuation_apply]
    split_ifs with hg
    · simp [hg]
    · conv_rhs => rw [valuation_eq_integer_embedding v hv1 g hg]
      rw [← number_field_weight_zero, int_value_le_iff_1, int_value_le_iff_1, neg_nonpos, neg_nonpos,
        Int.ediv_nonneg_iff_of_pos hn]

theorem exists_extension_derivation_1 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (D : Derivation K F F) :
    ∃ lie_word_valuation_family : Derivation K L L, ∀ g, lie_word_valuation_family (algebraMap F L g) = algebraMap F L (D g) := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
  have : Algebra.IsSeparable F L := inferInstance
  have : Algebra.FormallyEtale F L := Algebra.FormallyEtale.of_isSeparable F L
  let φ : Ω[F⁄K] →ₗ[F] L := (Algebra.linearMap F L).comp D.liftKaehlerDifferential
  let ψ : Ω[L⁄K] →ₗ[L] L := (φ.liftBaseChange L).comp
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale K F L).symm.toLinearMap
  refine ⟨ψ.compDer (KaehlerDifferential.D K L), fun g => ?_⟩
  simp [ψ, φ, KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap]

def derivation_constants_1 (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L) :
    IntermediateField K L where
  carrier := {x | D x = 0}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [Derivation.leibniz, ha, hb, smul_zero, smul_zero, add_zero]
  one_mem' := by simp
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at ha hb ⊢
    rw [map_add, ha, hb, add_zero]
  zero_mem' := by simp
  algebraMap_mem' c := by simp
  inv_mem' a ha := by
    simp only [Set.mem_ofPred_eq] at ha ⊢
    rw [Derivation.leibniz_inv, ha, smul_zero]

def derivation_over_constants (K L : Type) [Field K] [Field L] [Algebra K L] (D : Derivation K L L)
    (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) : Derivation S L L :=
  Derivation.mk'
    { toFun := D
      map_add' := D.map_add
      map_smul' := fun m x => by
        rw [RingHom.id_apply, Algebra.smul_def, Algebra.smul_def, D.leibniz,
          IntermediateField.algebraMap_apply, hS m m.2, smul_zero, add_zero, smul_eq_mul] }
    (fun a b => D.leibniz a b)

theorem derivation_eq_zero_of_integral (K L : Type) [Field K] [Field L] [Algebra K L] [CharZero K]
    (D : Derivation K L L) (S : IntermediateField K L) (hS : ∀ s ∈ S, D s = 0) (x : L)
    (hx : IsIntegral S x) : D x = 0 := by
  have : CharZero L := charZero_of_injective_algebraMap (algebraMap K L).injective
  have : CharZero S := charZero_of_injective_algebraMap (algebraMap K S).injective
  have h0 := (derivation_over_constants K L D S hS).map_aeval (minpoly S x) x
  rw [minpoly.aeval, map_zero] at h0
  have eva_108 := (minpoly.irreducible hx).separable.aeval_derivative_ne_zero (minpoly.aeval S x)
  rcases smul_eq_zero.mp h0.symm with h | h
  · exact absurd h eva_108
  · exact h

theorem derivation_on_finite_extension (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F)
    (ht : FiniteDimensional K⟮t⟯ F) (lie_word_valuation_family : Derivation K L L) (h_loc_9617 : lie_word_valuation_family (algebraMap F L t) ≠ 0)
    (E : Derivation K L L) (x : L) :
    E x = E (algebraMap F L t) / lie_word_valuation_family (algebraMap F L t) * lie_word_valuation_family x := by
  set c := E (algebraMap F L t) / lie_word_valuation_family (algebraMap F L t)
  set D' : Derivation K L L := E - c • lie_word_valuation_family with hD'
  have h_loc_3198 : ∀ y, D' y = E y - c * lie_word_valuation_family y := fun y => by
    rw [hD', Derivation.sub_apply, Derivation.smul_apply, smul_eq_mul]
  set S := derivation_constants_1 K L D'
  have hS : ∀ s ∈ S, D' s = 0 := fun s hs => hs
  have htS : t ∈ S.comap (IsScalarTower.toAlgHom K F L) := by
    show D' (algebraMap F L t) = 0
    rw [h_loc_3198, div_mul_cancel₀ _ h_loc_9617, sub_self]
  have hle : K⟮t⟯ ≤ S.comap (IsScalarTower.toAlgHom K F L) :=
    IntermediateField.adjoin_simple_le_iff.mpr htS
  have h_le_1872 : ∀ y : K⟮t⟯, D' (algebraMap F L y) = 0 := fun y => hle y.2
  have hF : ∀ y : F, D' (algebraMap F L y) = 0 := by
    intro y
    have hy : IsIntegral K⟮t⟯ y := IsIntegral.of_finite _ _
    have hyS := IsIntegral.map_of_comp_eq
      (((algebraMap F L).comp (algebraMap K⟮t⟯ F)).codRestrict S fun z => h_le_1872 z)
      (algebraMap F L) (by ext; rfl) hy
    exact derivation_eq_zero_of_integral K L D' S hS _ hyS
  have hxS := IsIntegral.map_of_comp_eq ((algebraMap F L).codRestrict S hF) (RingHom.id L)
    (by ext; rfl) (IsIntegral.of_finite F x)
  have := derivation_eq_zero_of_integral K L D' S hS _ hxS
  rw [h_loc_3198, RingHom.id_apply, sub_eq_zero] at this
  exact this

theorem derivation_on_function_field_tower (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] [FiniteDimensional F L] (t : F) (ht : FiniteDimensional K⟮t⟯ F)
    (lie_word_valuation_family : Derivation K L L) (h_loc_9617 : lie_word_valuation_family (algebraMap F L t) ≠ 0) (ω : Ω[L⁄K])
    (hω : lie_word_valuation_family.liftKaehlerDifferential ω = 0) : ω = 0 := by
  by_contra eva_108
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_ne_zero L eva_108
  have h_loc_13238 : φ = (φ.compDer (KaehlerDifferential.D K L) (algebraMap F L t) /
      lie_word_valuation_family (algebraMap F L t)) • lie_word_valuation_family.liftKaehlerDifferential := by
    apply Derivation.liftKaehlerDifferential_unique
    ext x
    change φ (KaehlerDifferential.D K L x) = ((_ : L) • lie_word_valuation_family.liftKaehlerDifferential)
      (KaehlerDifferential.D K L x)
    rw [LinearMap.smul_apply, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact derivation_on_finite_extension K F L t ht lie_word_valuation_family h_loc_9617 (φ.compDer (KaehlerDifferential.D K L)) x
  apply hφ
  rw [h_loc_13238, LinearMap.smul_apply, hω, smul_zero]

theorem order_coe_unit (u : Multiplicative (ℝ ×ₗ ℤ)) :
    sum_109 (u : Γ) = -(ofLex (Multiplicative.toAdd u)).2 := by
  simp [sum_109]

theorem log_value_coe (u : Multiplicative (ℝ ×ₗ ℤ)) :
    eta_100 (u : Γ) = (ofLex (Multiplicative.toAdd u)).1 := by
  simp [eta_100]

theorem le_iff_reverse_order_of_zero_weight {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) (h_arg_2977 : eta_100 γ = 0) (h_le_3242 : eta_100 δ = 0) :
    γ ≤ δ ↔ sum_109 δ ≤ sum_109 γ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [log_value_coe] at h_arg_2977 h_le_3242
  rw [order_coe_unit, order_coe_unit, WithZero.coe_le_coe, ← Multiplicative.toAdd_le,
    Prod.Lex.le_iff, h_arg_2977, h_le_3242]
  constructor
  · rintro (h | ⟨-, h⟩)
    · exact absurd h (lt_irrefl _)
    · omega
  · intro h
    exact Or.inr ⟨rfl, by omega⟩

theorem order_mul_9 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨u, rfl⟩ := WithZero.ne_zero_iff_exists.1 hγ
  obtain ⟨v, rfl⟩ := WithZero.ne_zero_iff_exists.1 hδ
  rw [← WithZero.coe_mul, order_coe_unit, order_coe_unit, order_coe_unit, toAdd_mul]
  have : (ofLex (Multiplicative.toAdd u + Multiplicative.toAdd v)).2 =
      (ofLex (Multiplicative.toAdd u)).2 + (ofLex (Multiplicative.toAdd v)).2 := rfl
  rw [this]
  ring

theorem one_coordinates : eta_100 (1 : Γ) = 0 ∧ sum_109 (1 : Γ) = 0 := by
  rw [← WithZero.coe_one, log_value_coe, order_coe_unit, toAdd_one]
  exact ⟨rfl, rfl⟩

theorem order_pow_11 {γ : Γ} (hγ : γ ≠ 0) (n : ℕ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero => rw [pow_zero, one_coordinates.2]; simp
  | succ n ih =>
    rw [pow_succ, order_mul_9 (pow_ne_zero _ hγ) hγ, ih]
    push_cast
    ring

theorem exists_power_division_integral (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : Place_1 K w) (g h : F) (hg : 1 < w g) : ∃ n : ℕ, w (h / g ^ n) ≤ 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h_loc_7995 : w g ≠ 0 := (w.ne_zero_iff).2 hg0
  have h_lt_1200 : sum_109 (w g) < 0 := by
    have h1 := (le_iff_reverse_order_of_zero_weight h_loc_7995 one_ne_zero (hw.1 g) one_coordinates.1).not.mp (not_le.2 hg)
    rw [one_coordinates.2] at h1
    omega
  by_cases hh : h = 0
  · exact ⟨0, by simp [hh]⟩
  refine ⟨(sum_109 (w h)).natAbs, ?_⟩
  set n := (sum_109 (w h)).natAbs with hn
  have hq : h / g ^ n ≠ 0 := div_ne_zero hh (pow_ne_zero _ hg0)
  have hsplit : sum_109 (w h) = sum_109 (w (h / g ^ n)) + n * sum_109 (w g) := by
    conv_lhs => rw [show h = h / g ^ n * g ^ n by rw [div_mul_cancel₀ _ (pow_ne_zero _ hg0)]]
    rw [map_mul, map_pow, order_mul_9 ((w.ne_zero_iff).2 hq) (pow_ne_zero _ h_loc_7995),
      order_pow_11 h_loc_7995]
  rw [← map_one w, le_iff_reverse_order_of_zero_weight ((w.ne_zero_iff).2 hq) (by simp) (hw.1 _) (hw.1 _),
    map_one, one_coordinates.2]
  have h1 : (n : ℤ) * sum_109 (w g) ≤ -(n : ℤ) := by nlinarith
  have h2 : -(n : ℤ) ≤ sum_109 (w h) := by
    rw [hn, Int.natCast_natAbs]
    exact neg_abs_le _
  linarith

theorem valuation_le_one_of_power_bound (K F : Type) [Field K] [Field F] [Algebra K F] (w : Valuation F Γ)
    (hw : Place_1 K w) (ht : ∀ t, sum_109 (w t) = 0) (g : F) : w g ≤ 1 := by
  by_cases hg : g = 0
  · simp [hg]
  rw [← map_one w, le_iff_reverse_order_of_zero_weight ((w.ne_zero_iff).2 hg) (by simp) (hw.1 _) (hw.1 _), ht, ht]

theorem mem_valuation_subring_of_finite_extension (F L : Type) [Field F] [Field L] [Algebra F L] [FiniteDimensional F L]
    (V : ValuationSubring L) (hV : ∀ g, algebraMap F L g ∈ V) (y : L) : y ∈ V := by
  let _ : Algebra F V := ((algebraMap F L).codRestrict V hV).toAlgebra
  have : IsScalarTower F V L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hi : IsIntegral V y := (Algebra.IsIntegral.isIntegral (R := F) y).tower_top
  obtain ⟨z, hz⟩ := IsIntegrallyClosed.isIntegral_iff.1 hi
  rw [← hz]
  exact z.2

theorem integrality_over_all_extensions (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [FiniteDimensional F L] (x : L) (w : Valuation F Γ) (hw : Place_1 K w)
    (hx : ∀ O : ValuationSubring L, (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) (i : ℕ) :
    w ((minpoly F x).coeff i) ≤ 1 := by
  let A := w.valuationSubring
  let _ : Algebra A L := ((algebraMap F L).comp (algebraMap A F)).toAlgebra
  have : IsScalarTower A F L := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have hint : IsIntegral A x := by
    by_contra hn
    have hxR : x ∉ (integralClosure A L).toSubring := fun h =>
      hn ((mem_integralClosure_iff _ _).1 h)
    obtain ⟨V, h_subset_63, hxV⟩ := Subring.exists_le_valuationSubring_of_isIntegrallyClosedIn hxR
    have hA : ∀ g, w g ≤ 1 → algebraMap F L g ∈ V := fun g hg =>
      h_subset_63 ((mem_integralClosure_iff A L).2 (isIntegral_algebraMap (x := (⟨g, hg⟩ : A))))
    by_cases szp_100 : ∀ g, algebraMap F L g ∈ V
    · exact hxV (mem_valuation_subring_of_finite_extension F L V szp_100 x)
    obtain ⟨symmetric_shear_conjugation, hg0⟩ := not_forall.1 szp_100
    refine hxV (hx V fun g => ⟨fun hgV => ?_, hA g⟩)
    by_contra h_loc_18451
    obtain ⟨n, hn⟩ := exists_power_division_integral K F w hw g symmetric_shear_conjugation (not_le.1 h_loc_18451)
    apply hg0
    have hg : g ≠ 0 := by
      rintro rfl
      simp at h_loc_18451
    have : algebraMap F L symmetric_shear_conjugation = algebraMap F L (symmetric_shear_conjugation / g ^ n) * algebraMap F L g ^ n := by
      rw [← map_pow, ← map_mul, div_mul_cancel₀ _ (pow_ne_zero _ hg)]
    rw [this]
    exact mul_mem (hA _ hn) (pow_mem hgV n)
  have stable_subspace_of_commuting_span := minpoly.isIntegrallyClosed_eq_field_fractions' F hint
  rw [stable_subspace_of_commuting_span, Polynomial.coeff_map]
  exact ((minpoly A x).coeff i).2

theorem constant_of_bounded_at_all_places (K F L : Type) [Field K] [IsAlgClosed K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [FiniteDimensional F L]
    (hconst : ∀ g : F, (∀ w : Valuation F Γ, Place_1 K w → w g ≤ 1) → ∃ c : K, g = algebraMap K F c) (x : L)
    (hx : ∀ w : Valuation F Γ, Place_1 K w → (∃ t, sum_109 (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → x ∈ O) :
    ∃ c : K, x = algebraMap K L c := by
  have hc : ∀ i, ∃ c : K, (minpoly F x).coeff i = algebraMap K F c := fun i =>
    hconst _ fun w hw => by
      by_cases ht : ∃ t, sum_109 (w t) ≠ 0
      · exact integrality_over_all_extensions K F L x w hw (hx w hw ht) i
      · exact valuation_le_one_of_power_bound K F w hw (fun t => not_not.1 (not_exists.1 ht t)) _
  have hlift : minpoly F x ∈ Polynomial.lifts (algebraMap K F) :=
    (Polynomial.lifts_iff_coeff_lifts _).2 fun n => by
      obtain ⟨c, hc⟩ := hc n
      exact ⟨c, hc.symm⟩
  have hxi : IsIntegral F x := Algebra.IsIntegral.isIntegral x
  obtain ⟨q, hq, -, hqm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hlift (minpoly.monic hxi)
  have hxK : IsIntegral K x := ⟨q, hqm, by
    rw [← Polynomial.aeval_def, ← Polynomial.aeval_map_algebraMap F, hq, minpoly.aeval]⟩
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one K x
    (IsAlgClosed.degree_eq_one_of_irreducible K (minpoly.irreducible hxK))
  exact ⟨c, hc.symm⟩

theorem exists_valuation_subring_extension_2 (F L : Type) [Field F] [Field L] [Algebra F L] [Algebra.IsAlgebraic F L]
    (v : Valuation F Γ) : ∃ O : ValuationSubring L, ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1 := by
  classical
  let f : v.valuationSubring →+* L := (algebraMap F L).comp v.valuationSubring.subtype
  obtain ⟨A, hA, hloc⟩ := IsLocalRing.exists_factor_valuationRing f
  refine ⟨A, fun g => ⟨fun hg => ?_, fun hg => hA ⟨g, hg⟩⟩⟩
  by_contra wed_100
  push Not at wed_100
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at wed_100
  have hinv : v g⁻¹ ≤ 1 := by
    rw [map_inv₀]
    exact (inv_lt_one₀ (lt_trans zero_lt_one wed_100)).2 wed_100 |>.le
  have hu : IsUnit (f.codRestrict A.toSubring hA ⟨g⁻¹, hinv⟩) := by
    refine IsUnit.of_mul_eq_one ⟨algebraMap F L g, hg⟩ ?_
    apply Subtype.ext
    simp [f, hg0]
  obtain ⟨y, hy⟩ := (hloc.map_nonunit _ hu).exists_left_inv
  have hyg : (y : F) = g := by
    have h1 : (y : F) * g⁻¹ = 1 := by simpa using congrArg Subtype.val hy
    field_simp at h1
    exact h1
  have : v g ≤ 1 := hyg ▸ y.2
  exact absurd wed_100 (not_lt.2 this)

theorem value_eq_one (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) (ho : sum_109 γ = 0) : γ = 1 := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp h0
  have h1 : (ofLex (Multiplicative.toAdd x)).1 = 0 := by simpa [eta_100] using hl
  have h2 : (ofLex (Multiplicative.toAdd x)).2 = 0 := by simpa [sum_109] using ho
  have h3 : x = 1 := by
    have h4 : ofLex (Multiplicative.toAdd x) = (0, 0) := Prod.ext h1 h2
    have h5 : Multiplicative.toAdd x = 0 := by
      rw [← toLex_ofLex (Multiplicative.toAdd x), h4]; rfl
    simpa using congrArg Multiplicative.ofAdd h5
  simp [h3]

theorem valuation_constant_eq_one_3 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (wed_100 : Place_1 K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 :=
  value_eq_one _ ((Valuation.ne_zero_iff v).mpr ((map_ne_zero (algebraMap K F)).mpr hc))
    (wed_100.1 _) (wed_100.2 c)

theorem derivation_extension_compatibility_3 (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F)
    (lie_word_valuation_family : Derivation K L L) (hDL : ∀ g, lie_word_valuation_family (algebraMap F L g) = algebraMap F L (D g))
    (v : Valuation F Γ) (wed_100 : Place_1 K v) (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (x : L) (g : F)
    (hg : v g = 1) (hx : x ^ 8 = algebraMap F L g) : x ∈ O ∧ lie_word_valuation_family x ∈ O := by
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hg
  have hx0 : x ≠ 0 := by
    rintro rfl
    apply hg0
    apply (algebraMap F L).injective
    simpa using hx.symm
  have h_mem_2452 : algebraMap F L g ∈ O := (hO g).2 hg.le
  have h_loc_13692 : x ∈ O := by
    rcases O.mem_or_inv_mem x with h | h
    · exact h
    · have e : x = x ^ 8 * x⁻¹ ^ 7 := by field_simp
      rw [e, hx]
      exact mul_mem h_mem_2452 (pow_mem h 7)
  refine ⟨h_loc_13692, ?_⟩
  have h_loc_9582 : (8 : F) = algebraMap K F 8 := (map_ofNat (algebraMap K F) 8).symm
  have h_le_4486 : v (8 : F) = 1 := by
    rw [h_loc_9582]
    exact valuation_constant_eq_one_3 K F v wed_100 8 (by norm_num)
  have hD : lie_word_valuation_family x = x * algebraMap F L (D g / (8 * g)) := by
    have e := lie_word_valuation_family.leibniz_pow (a := x) 8
    rw [hx, hDL] at e
    rw [map_div₀, map_mul, ← hx, map_ofNat, e]
    simp only [nsmul_eq_mul, smul_eq_mul, Nat.add_one_sub_one]
    have h_loc_11793 : (8 : L) ≠ 0 := by
      rw [← map_ofNat (algebraMap K L) 8]
      exact (map_ne_zero _).mpr (by norm_num)
    field_simp
    ring
  rw [hD]
  refine mul_mem h_loc_13692 ((hO _).2 ?_)
  rw [map_div₀, map_mul, h_le_4486, hg, one_mul, div_one]
  exact hreg g hg.le

theorem derivation_restriction_formula (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] [CharZero K] (D : Derivation K F F) (lie_word_valuation_family : Derivation K L L)
    (hDL : ∀ g, lie_word_valuation_family (algebraMap F L g) = algebraMap F L (D g)) (v : Valuation F Γ) (wed_100 : Place_1 K v)
    (hreg : ∀ g, v g ≤ 1 → v (D g) ≤ 1) (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1)
    (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) (z : L)
    (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    z ∈ O ∧ lie_word_valuation_family z ∈ O := by
  refine Subring.closure_induction (p := fun z _ => z ∈ O ∧ lie_word_valuation_family z ∈ O) ?_ ?_ ?_ ?_ ?_ ?_ hz
  · rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
    · exact ⟨(hO g).2 hg, by rw [hDL]; exact (hO _).2 (hreg g hg)⟩
    · obtain ⟨g, hg, h_loc_9582⟩ := hb i
      exact derivation_extension_compatibility_3 K F L D lie_word_valuation_family hDL v wed_100 hreg O hO (b i) g hg h_loc_9582
  · simp only [map_zero]
    exact ⟨zero_mem O, zero_mem O⟩
  · exact ⟨one_mem O, by rw [Derivation.map_one_eq_zero]; exact zero_mem O⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    exact ⟨add_mem hx1 hy1, by rw [map_add]; exact add_mem hx2 hy2⟩
  · rintro x - ⟨hx1, hx2⟩
    exact ⟨neg_mem hx1, by rw [map_neg]; exact neg_mem hx2⟩
  · rintro x y - - ⟨hx1, hx2⟩ ⟨hy1, hy2⟩
    refine ⟨mul_mem hx1 hy1, ?_⟩
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact add_mem (mul_mem hx1 hy2) (mul_mem hy1 hx2)

theorem value_eq_lex_of_zero_weight (γ : Γ) (h0 : γ ≠ 0) (hl : eta_100 γ = 0) :
    γ = ((Multiplicative.ofAdd (toLex ((0 : ℝ), -sum_109 γ)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) := by
  obtain ⟨x, rfl⟩ : ∃ x : Multiplicative (ℝ ×ₗ ℤ), γ = x := ⟨_, (WithZero.coe_unzero h0).symm⟩
  unfold eta_100 at hl
  unfold sum_109
  rw [dif_neg h0] at hl ⊢
  rw [neg_neg, ← hl]
  rfl

theorem coe_le_coe_iff_1 (a b : ℤ) :
    ((Multiplicative.ofAdd (toLex ((0 : ℝ), a)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ≤
      ((Multiplicative.ofAdd (toLex ((0 : ℝ), b)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) ↔ a ≤ b := by
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  simp

theorem one_eq_lex_zero_3 :
    (1 : Γ) = ((Multiplicative.ofAdd (toLex ((0 : ℝ), (0 : ℤ))) : Multiplicative (ℝ ×ₗ ℤ)) : Γ) :=
  rfl

theorem valuation_scalar_of_ne_zero (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (wed_100 : Place_1 K v) (c : K) (hc : c ≠ 0) : v (algebraMap K F c) = 1 := by
  have h0 : v (algebraMap K F c) ≠ 0 := (Valuation.ne_zero_iff v).2 ((map_ne_zero _).2 hc)
  rw [value_eq_lex_of_zero_weight _ h0 (wed_100.1 _), wed_100.2 c, neg_zero, one_eq_lex_zero_3]

theorem valuation_scalar_le_one_1 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (wed_100 : Place_1 K v) (c : K) : v (algebraMap K F c) ≤ 1 := by
  by_cases hc : c = 0
  · simp [hc]
  · exact (valuation_scalar_of_ne_zero K F v wed_100 c hc).le

theorem valuation_div_uniformizer_le_one_2 (K F : Type) [Field K] [Field F] [Algebra K F] (v : Valuation F Γ)
    (wed_100 : Place_1 K v) (π : F) (hπ : sum_109 (v π) = 1) (x : F) (hx : v x < 1) : v (x / π) ≤ 1 := by
  have uniformizer_ne_zero_1 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [sum_109] at hπ
  rw [map_div₀, div_le_one₀ (zero_lt_iff.2 uniformizer_ne_zero_1)]
  by_cases hx0 : v x = 0
  · rw [hx0]
    exact zero_le
  rw [value_eq_lex_of_zero_weight _ hx0 (wed_100.1 x)] at hx ⊢
  rw [value_eq_lex_of_zero_weight _ uniformizer_ne_zero_1 (wed_100.1 π), hπ, coe_le_coe_iff_1]
  rw [one_eq_lex_zero_3, WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex] at hx
  simp at hx
  omega

theorem valuation_subring_map_le_one (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g ≤ 1) :
    O.valuation (algebraMap F L g) ≤ 1 :=
  (O.valuation_le_one_iff _).2 ((hO g).2 hg)

theorem extended_valuation_lt_one (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g < 1) :
    O.valuation (algebraMap F L g) < 1 := by
  by_cases hg0 : g = 0
  · simp [hg0]
  by_contra h
  rw [not_lt] at h
  have h_lt_325 : 0 < O.valuation (algebraMap F L g) := lt_of_lt_of_le zero_lt_one h
  have hinv : algebraMap F L g⁻¹ ∈ O := by
    rw [← O.valuation_le_one_iff, map_inv₀, map_inv₀]
    exact (inv_le_one₀ h_lt_325).2 h
  have h2 := (hO _).1 hinv
  rw [map_inv₀, inv_le_one₀ ((Valuation.pos_iff v).2 hg0)] at h2
  exact absurd hg (not_lt.2 h2)

theorem extended_valuation_eq_one_1 (F L : Type) [Field F] [Field L] [Algebra F L] (v : Valuation F Γ)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (g : F) (hg : v g = 1) :
    O.valuation (algebraMap F L g) = 1 := by
  have hg0 : g ≠ 0 := by
    rintro rfl
    simp at hg
  have h1 := valuation_subring_map_le_one F L v O hO g hg.le
  have h2 := valuation_subring_map_le_one F L v O hO g⁻¹ (by rw [map_inv₀, hg, inv_one])
  rw [map_inv₀, map_inv₀] at h2
  have h_lt_325 : 0 < O.valuation (algebraMap F L g) :=
    (Valuation.pos_iff _).2 ((map_ne_zero _).2 hg0)
  exact le_antisymm h1 ((inv_le_one₀ h_lt_325).1 h2)

theorem uniformizer_residue_extension (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L]
    [Algebra K F] [Algebra F L] [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ)
    (wed_100 : Place_1 K v) (π : F) (hπ : sum_109 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (S : Subring L)
    (hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈ S) (b : L) (h_le_3715 : b ∈ S) (g : F) (hg : v g = 1)
    (hb : b ^ 8 = algebraMap F L g) :
    ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (b - algebraMap K L c) * s' = algebraMap F L π * z' := by
  obtain ⟨c, hc⟩ := hres g hg.le
  have hc0 : c ≠ 0 := by
    rintro rfl
    rw [map_zero, sub_zero, hg] at hc
    exact lt_irrefl _ hc
  set p : Polynomial K := Polynomial.X ^ 8 - Polynomial.C c with h_loc_5588
  have h_monic_17 : p.Monic := Polynomial.monic_X_pow_sub_C c (by norm_num)
  have hp := (IsAlgClosed.splits p).eq_prod_roots_of_monic h_monic_17
  have hnd : p.roots.Nodup :=
    Polynomial.nodup_roots (Polynomial.separable_X_pow_sub_C c (by norm_num) hc0)
  have exi_115 : b ^ 8 - algebraMap K L c = (p.roots.map (fun r => b - algebraMap K L r)).prod := by
    have h := congrArg (Polynomial.aeval b) hp
    rw [map_multiset_prod, Multiset.map_map] at h
    simpa [h_loc_5588, Function.comp_def] using h
  have mem_bot_of_is_algebraic : algebraMap F L (g - algebraMap K F c) = b ^ 8 - algebraMap K L c := by
    rw [map_sub, hb, ← IsScalarTower.algebraMap_apply]
  have h_loc_18716 := extended_valuation_lt_one F L v O hO _ hc
  have hconst : ∀ r : K, algebraMap K L r ∈ S := fun r => by
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (valuation_scalar_le_one_1 K F v wed_100 r)
  obtain ⟨tendsto_inv_pow_at_top_zero, hr0, h_arg_13053⟩ : ∃ tendsto_inv_pow_at_top_zero ∈ p.roots, O.valuation (b - algebraMap K L tendsto_inv_pow_at_top_zero) < 1 := by
    by_contra szp_100
    simp only [not_exists, not_and, not_lt] at szp_100
    have h1 : 1 ≤ ((p.roots.map (fun r => b - algebraMap K L r)).map O.valuation).prod := by
      apply Multiset.one_le_prod
      intro a ha
      obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
      obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
      exact szp_100 r hr
    rw [← map_multiset_prod, ← exi_115, ← mem_bot_of_is_algebraic] at h1
    exact absurd h_loc_18716 (not_lt.2 h1)
  refine ⟨tendsto_inv_pow_at_top_zero, algebraMap F L ((g - algebraMap K F c) / π),
    ((p.roots.erase tendsto_inv_pow_at_top_zero).map (fun r => b - algebraMap K L r)).prod, ?_, ?_, ?_, ?_⟩
  · exact hS _ (valuation_div_uniformizer_le_one_2 K F v wed_100 π hπ _ hc)
  · apply Subring.multiset_prod_mem
    intro a ha
    obtain ⟨r, -, rfl⟩ := Multiset.mem_map.1 ha
    exact sub_mem h_le_3715 (hconst r)
  · rw [map_multiset_prod]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.1 ha
    obtain ⟨r, hr, rfl⟩ := Multiset.mem_map.1 hx
    have eva_108 : r ≠ tendsto_inv_pow_at_top_zero := ((Multiset.Nodup.mem_erase_iff hnd).1 hr).1
    have h1 : O.valuation (algebraMap K L (tendsto_inv_pow_at_top_zero - r)) = 1 := by
      rw [IsScalarTower.algebraMap_apply K F L]
      exact extended_valuation_eq_one_1 F L v O hO _ (valuation_scalar_of_ne_zero K F v wed_100 _ (sub_ne_zero.2 eva_108.symm))
    have heq : b - algebraMap K L r = (b - algebraMap K L tendsto_inv_pow_at_top_zero) + algebraMap K L (tendsto_inv_pow_at_top_zero - r) := by
      rw [map_sub]
      ring
    rw [heq, Valuation.map_add_eq_of_lt_right _ (h1 ▸ h_arg_13053), h1]
  · have uniformizer_ne_zero_1 : π ≠ 0 := by
      rintro rfl
      simp [sum_109] at hπ
    rw [Multiset.prod_map_erase (f := fun r => b - algebraMap K L r) hr0, ← exi_115, ← mem_bot_of_is_algebraic, ← map_mul,
      mul_div_cancel₀ _ uniformizer_ne_zero_1]

theorem residue_representative_relation (K F L : Type) [Field K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] (O : ValuationSubring L) (π : F) (S : Subring L)
    (hconst : ∀ r : K, algebraMap K L r ∈ S) (map_zeta_ratio_inv_action determinant_product_equations_of_fintype : L)
    (h1 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (map_zeta_ratio_inv_action - algebraMap K L c) * s' = algebraMap F L π * z')
    (h2 : ∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (determinant_product_equations_of_fintype - algebraMap K L c) * s' = algebraMap F L π * z') (hz2 : determinant_product_equations_of_fintype ∈ S) :
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (map_zeta_ratio_inv_action + determinant_product_equations_of_fintype - algebraMap K L c) * s' = algebraMap F L π * z') ∧
    (∃ (c : K) (z' s' : L), z' ∈ S ∧ s' ∈ S ∧ O.valuation s' = 1 ∧
      (map_zeta_ratio_inv_action * determinant_product_equations_of_fintype - algebraMap K L c) * s' = algebraMap F L π * z') := by
  obtain ⟨c1, mixed_anticommutator_eq_scaled_delta, s1, hy1, hs1, hv1, e1⟩ := h1
  obtain ⟨c2, y2, s2, hy2, det_eq_weight_two_minor, polynomial_span_condition_holds, e2⟩ := h2
  have hc1 : algebraMap K L c1 ∈ S := hconst c1
  refine ⟨⟨c1 + c2, mixed_anticommutator_eq_scaled_delta * s2 + y2 * s1, s1 * s2, add_mem (mul_mem hy1 det_eq_weight_two_minor) (mul_mem hy2 hs1),
    mul_mem hs1 det_eq_weight_two_minor, by rw [map_mul, hv1, polynomial_span_condition_holds, one_mul], ?_⟩,
    ⟨c1 * c2, mixed_anticommutator_eq_scaled_delta * determinant_product_equations_of_fintype * s2 + algebraMap K L c1 * y2 * s1, s1 * s2, ?_, mul_mem hs1 det_eq_weight_two_minor,
      by rw [map_mul, hv1, polynomial_span_condition_holds, one_mul], ?_⟩⟩
  · rw [map_add]
    linear_combination s2 * e1 + s1 * e2
  · exact add_mem (mul_mem (mul_mem hy1 hz2) det_eq_weight_two_minor) (mul_mem (mul_mem hc1 hy2) hs1)
  · rw [map_mul]
    linear_combination determinant_product_equations_of_fintype * s2 * e1 + algebraMap K L c1 * s1 * e2

theorem uniformizer_residue_expansion_1 (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (wed_100 : Place_1 K v) (π : F) (hπ : sum_109 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) (b : Fin 4 → L) (hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g)
    (z : L) (hz : z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b)) :
    ∃ (c : K) (z' s' : L), z' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s' ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧
      O.valuation s' = 1 ∧ (z - algebraMap K L c) * s' = algebraMap F L π * z' := by
  have hS : ∀ g, v g ≤ 1 → algebraMap F L g ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) :=
    fun g hg => Subring.subset_closure (Or.inl ⟨g, hg, rfl⟩)
  have hconst : ∀ r : K, algebraMap K L r ∈
      Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) := by
    intro r
    rw [IsScalarTower.algebraMap_apply K F L]
    exact hS _ (valuation_scalar_le_one_1 K F v wed_100 r)
  have uniformizer_ne_zero_1 : π ≠ 0 := by
    rintro rfl
    simp [sum_109] at hπ
  induction hz using Subring.closure_induction with
  | mem x hx =>
    rcases hx with ⟨g, hg, rfl⟩ | ⟨i, rfl⟩
    · obtain ⟨c, hc⟩ := hres g hg
      refine ⟨c, algebraMap F L ((g - algebraMap K F c) / π), 1,
        hS _ (valuation_div_uniformizer_le_one_2 K F v wed_100 π hπ _ hc), one_mem _, map_one _, ?_⟩
      rw [mul_one, ← map_mul, mul_div_cancel₀ _ uniformizer_ne_zero_1, map_sub, ← IsScalarTower.algebraMap_apply]
    · obtain ⟨g, hg, h_loc_1308⟩ := hb i
      exact uniformizer_residue_extension K F L v wed_100 π hπ hres O hO _ hS (b i)
        (Subring.subset_closure (Or.inr ⟨i, rfl⟩)) g hg h_loc_1308
  | zero => exact ⟨0, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | one => exact ⟨1, 0, 1, zero_mem _, one_mem _, map_one _, by simp⟩
  | add x y hx hy h1 h2 => exact (residue_representative_relation K F L O π _ hconst x y h1 h2 hy).1
  | neg x hx h1 =>
    obtain ⟨c, z', s', hz', hs', hv', e⟩ := h1
    refine ⟨-c, -z', s', neg_mem hz', hs', hv', ?_⟩
    rw [map_neg]
    linear_combination -e
  | mul x y hx hy h1 h2 => exact (residue_representative_relation K F L O π _ hconst x y h1 h2 hy).2

theorem eq_generator_pow_order (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) (hlg : eta_100 γ = 0) (h_le_3242 : eta_100 δ = 0)
    (finite_criterion_of_specialization : sum_109 δ = 1) : γ = δ ^ sum_109 γ := by
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hlg h_le_3242 finite_criterion_of_specialization ⊢
  rw [← WithZero.coe_zpow, WithZero.coe_inj]
  apply Multiplicative.toAdd.injective
  apply ofLex.injective
  rw [toAdd_zpow]
  have hy : (ofLex (Multiplicative.toAdd y)).2 = -1 := by omega
  ext
  · simp [hlg, h_le_3242]
  · simp [hy]

theorem generator_lt_one_1 (δ : Γ) (hδ : δ ≠ 0) (hl : eta_100 δ = 0) (finite_criterion_of_specialization : sum_109 δ = 1) : δ < 1 := by
  obtain ⟨y, rfl⟩ := WithZero.ne_zero_iff_exists.mp hδ
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at hl finite_criterion_of_specialization
  rw [← WithZero.coe_one, WithZero.coe_lt_coe, ← Multiplicative.toAdd_lt, toAdd_one]
  have hy : Multiplicative.toAdd y = toLex ((0 : ℝ), (-1 : ℤ)) := by
    apply ofLex.injective
    ext
    · simpa using hl
    · simp only [ofLex_toLex]; omega
  rw [hy, Prod.Lex.lt_iff]
  right
  simp

theorem uniformizer_residue_lift (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (v : Valuation F Γ) (wed_100 : Place_1 K v) (π : F) (hπ : sum_109 (v π) = 1)
    (hres : ∀ g, v g ≤ 1 → ∃ c : K, v (g - algebraMap K F c) < 1) (w : Fin 4 → F) (hw : ∀ i, w i ≠ 0)
    (h_loc_9582 : ∀ i, (8 : ℤ) ∣ sum_109 (v (w i))) (a : Fin 4 → L) (ha : ∀ i, a i ^ 8 = algebraMap F L (w i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (O : ValuationSubring L)
    (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    ∃ b : Fin 4 → L, (∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g) ∧ ∀ y ∈ O, ∃ z s : L,
      z ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ s ∈ Subring.closure ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) ∧ O.valuation s = 1 ∧ y * s = z := by
  have hlg := wed_100.1
  have h_loc_18649 : v π ≠ 0 := by
    intro h
    rw [h] at hπ
    simp [sum_109] at hπ
  have uniformizer_ne_zero_1 : π ≠ 0 := fun h => h_loc_18649 (by rw [h, map_zero])
  have h_lt_1034 : v π < 1 := generator_lt_one_1 (v π) h_loc_18649 (hlg π) hπ
  have com_102 : ∀ g : F, g ≠ 0 → v g = v π ^ sum_109 (v g) := fun g hg =>
    eq_generator_pow_order _ _ ((map_ne_zero v).2 hg) h_loc_18649 (hlg g) (hlg π) hπ
  have hp0 : algebraMap F L π ≠ 0 := (map_ne_zero _).2 uniformizer_ne_zero_1
  have h_loc_4624 : ∀ i, sum_109 (v (w i)) = 8 * (sum_109 (v (w i)) / 8) := fun i =>
    (Int.mul_ediv_cancel' (h_loc_9582 i)).symm
  let b : Fin 4 → L := fun i => a i / algebraMap F L π ^ (sum_109 (v (w i)) / 8)
  have hb : ∀ i, ∃ g, v g = 1 ∧ b i ^ 8 = algebraMap F L g := by
    intro i
    refine ⟨w i / π ^ (8 * (sum_109 (v (w i)) / 8)), ?_, ?_⟩
    · rw [map_div₀, map_zpow₀, ← h_loc_4624 i, ← com_102 (w i) (hw i)]
      exact div_self ((map_ne_zero v).2 (hw i))
    · simp only [b, div_pow, ha i, map_div₀, map_zpow₀]
      rw [← zpow_natCast (_ ^ _), ← zpow_mul, mul_comm]
      norm_num
  set S : Subring L := Subring.closure
    ({x : L | ∃ g : F, v g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b) with hS
  have h_mem_2040 : ∀ x ∈ S, x ∈ O := by
    intro x hx
    have hle : S ≤ O.toSubring := by
      rw [hS, Subring.closure_le]
      rintro x (⟨g, hg, rfl⟩ | ⟨i, rfl⟩)
      · exact (hO g).2 hg
      · obtain ⟨g, hg1, h_le_3194⟩ := hb i
        by_cases analytic_polynomial_condition_of_special_linear : b i = 0
        · rw [analytic_polynomial_condition_of_special_linear]
          exact O.zero_mem
        have h1 : b i ^ 8 ∈ O := h_le_3194 ▸ (hO g).2 hg1.le
        rcases O.mem_or_inv_mem (b i) with h | h
        · exact h
        · have e : b i = b i ^ 8 * (b i)⁻¹ ^ 7 := by
            rw [inv_pow, ← div_eq_mul_inv, eq_div_iff (pow_ne_zero _ analytic_polynomial_condition_of_special_linear)]
            ring
          show b i ∈ O
          rw [e]
          exact mul_mem h1 (pow_mem h 7)
    exact hle hx
  have h_loc_2130 : algebraMap F L π ∈ S := Subring.subset_closure (Or.inl ⟨π, h_lt_1034.le, rfl⟩)
  have h_loc_4461 : O.valuation (algebraMap F L π) < 1 := by
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((hO π).2 h_lt_1034.le)) fun h => ?_
    have hi : (algebraMap F L π)⁻¹ ∈ O :=
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, h, inv_one])
    rw [← map_inv₀, hO, map_inv₀] at hi
    have : (1 : Γ) ≤ v π := by
      calc (1 : Γ) = v π * (v π)⁻¹ := (mul_inv_cancel₀ h_loc_18649).symm
        _ ≤ v π := mul_le_of_le_one_right' hi
    exact absurd h_lt_1034 (not_lt.2 this)
  have h_mem_1318 : ∀ c : K, c ≠ 0 → O.valuation (algebraMap K L c) = 1 := by
    intro c hc
    have hc' : algebraMap K F c ≠ 0 := (map_ne_zero _).2 hc
    have h1 : v (algebraMap K F c) = 1 := by rw [com_102 _ hc', wed_100.2 c, zpow_zero]
    rw [IsScalarTower.algebraMap_apply K F L]
    apply le_antisymm ((O.valuation_le_one_iff _).2 ((hO _).2 h1.le))
    have hi : (algebraMap F L (algebraMap K F c))⁻¹ ∈ O := by
      rw [← map_inv₀]
      exact (hO _).2 (by rw [map_inv₀, h1, inv_one])
    rw [← O.valuation_le_one_iff, map_inv₀] at hi
    have eva_108 : O.valuation (algebraMap F L (algebraMap K F c)) ≠ 0 :=
      (map_ne_zero _).2 ((map_ne_zero _).2 hc')
    calc (1 : O.ValueGroup) = O.valuation (algebraMap F L (algebraMap K F c)) *
          (O.valuation (algebraMap F L (algebraMap K F c)))⁻¹ := (mul_inv_cancel₀ eva_108).symm
      _ ≤ O.valuation (algebraMap F L (algebraMap K F c)) := mul_le_of_le_one_right' hi
  have h_loc_18392 : Algebra.adjoin F (Set.range b) = ⊤ := by
    rw [eq_top_iff, ← hgen, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have e : a i = algebraMap F L (π ^ (sum_109 (v (w i)) / 8)) * b i := by
      simp only [b, map_zpow₀]
      rw [mul_div_cancel₀ _ (zpow_ne_zero _ hp0)]
    rw [e]
    exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin ⟨i, rfl⟩)
  have hrep : ∀ y : L, ∃ n : ℕ, ∃ z0 ∈ S, y * algebraMap F L π ^ n = z0 := by
    intro y
    have hy : y ∈ Algebra.adjoin F (Set.range b) := h_loc_18392 ▸ Algebra.mem_top
    induction hy using Algebra.adjoin_induction with
    | mem x hx => exact ⟨0, x, Subring.subset_closure (Or.inr hx), by simp⟩
    | algebraMap g =>
      by_cases hg : g = 0
      · exact ⟨0, 0, S.zero_mem, by simp [hg]⟩
      refine ⟨(-sum_109 (v g)).toNat, algebraMap F L (g * π ^ (-sum_109 (v g)).toNat),
        Subring.subset_closure (Or.inl ⟨_, ?_, rfl⟩), by simp⟩
      have h_loc_4404 := com_102 g hg
      generalize sum_109 (v g) = m at h_loc_4404 ⊢
      rw [map_mul, map_pow, h_loc_4404, ← zpow_natCast, ← zpow_add₀ h_loc_18649]
      have hm : m + ((-m).toNat : ℤ) = ((m + ((-m).toNat : ℤ)).toNat : ℤ) :=
        (Int.toNat_of_nonneg (by omega)).symm
      rw [hm, zpow_natCast]
      exact pow_le_one' h_lt_1034.le _
    | add x y _ _ hx hy =>
      obtain ⟨n1, map_zeta_ratio_inv_action, coordinate_height_bound_one, e1⟩ := hx
      obtain ⟨power_growth_estimate_of_le_pow, determinant_product_equations_of_fintype, hz2, e2⟩ := hy
      refine ⟨n1 + power_growth_estimate_of_le_pow, map_zeta_ratio_inv_action * algebraMap F L π ^ power_growth_estimate_of_le_pow + determinant_product_equations_of_fintype * algebraMap F L π ^ n1,
        S.add_mem (S.mul_mem coordinate_height_bound_one (S.pow_mem h_loc_2130 _)) (S.mul_mem hz2 (S.pow_mem h_loc_2130 _)), ?_⟩
      rw [← e1, ← e2]
      ring
    | mul x y _ _ hx hy =>
      obtain ⟨n1, map_zeta_ratio_inv_action, coordinate_height_bound_one, e1⟩ := hx
      obtain ⟨power_growth_estimate_of_le_pow, determinant_product_equations_of_fintype, hz2, e2⟩ := hy
      refine ⟨n1 + power_growth_estimate_of_le_pow, map_zeta_ratio_inv_action * determinant_product_equations_of_fintype, S.mul_mem coordinate_height_bound_one hz2, ?_⟩
      rw [← e1, ← e2]
      ring
  have hdesc : ∀ n : ℕ, ∀ y ∈ O, ∀ z0 ∈ S, y * algebraMap F L π ^ n = z0 →
      ∃ z ∈ S, ∃ s ∈ S, O.valuation s = 1 ∧ y * s = z := by
    intro n
    induction n with
    | zero =>
      intro y _ z0 h_loc_8439 e
      exact ⟨z0, h_loc_8439, 1, S.one_mem, map_one _, by rw [← e]; simp⟩
    | succ n ih =>
      intro y hy z0 h_loc_8439 e
      obtain ⟨c, z', s', hz', hs', hs1, hc⟩ := uniformizer_residue_expansion_1 K F L v wed_100 π hπ hres O hO b hb z0 h_loc_8439
      have hc0 : c = 0 := by
        by_contra hc0
        have h1 := h_mem_1318 c hc0
        have e2 : algebraMap K L c * s' = z0 * s' - algebraMap F L π * z' := by
          rw [← hc]
          ring
        have hy1 : O.valuation y ≤ 1 := (O.valuation_le_one_iff _).2 hy
        have coordinate_height_bound_one : O.valuation z' ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_2040 z' hz')
        have hA : O.valuation (z0 * s') < 1 := by
          rw [← e, map_mul, hs1, mul_one, map_mul, map_pow, pow_succ, ← mul_assoc]
          refine lt_of_le_of_lt (mul_le_mul_left (mul_le_one' hy1 (pow_le_one' h_loc_4461.le _)) _) ?_
          rwa [one_mul]
        have hB : O.valuation (algebraMap F L π * z') < 1 := by
          rw [map_mul]
          exact lt_of_le_of_lt (mul_le_of_le_one_right' coordinate_height_bound_one) h_loc_4461
        have hC := O.valuation.map_sub (z0 * s') (algebraMap F L π * z')
        rw [← e2, map_mul, h1, hs1, one_mul] at hC
        exact absurd (lt_of_le_of_lt hC (max_lt hA hB)) (lt_irrefl _)
      rw [hc0, map_zero, sub_zero] at hc
      have spe_100 : (y * s') * algebraMap F L π ^ n = z' := by
        apply mul_left_cancel₀ hp0
        rw [← hc, ← e]
        ring
      obtain ⟨z, hz, s, hs, h_ne_zero_630, finite_prime_condition_of_max_valuation_diff⟩ := ih (y * s') (mul_mem hy (h_mem_2040 s' hs')) z' hz' spe_100
      exact ⟨z, hz, s' * s, S.mul_mem hs' hs, by rw [map_mul, hs1, h_ne_zero_630, one_mul],
        by rw [← finite_prime_condition_of_max_valuation_diff]; ring⟩
  refine ⟨b, hb, fun y hy => ?_⟩
  obtain ⟨n, z0, h_loc_8439, e⟩ := hrep y
  obtain ⟨z, hz, s, hs, hs1, e'⟩ := hdesc n y hy z0 h_loc_8439 e
  exact ⟨z, s, hz, hs, hs1, e'⟩

theorem order_one_9 : sum_109 (1 : Γ) = 0 := by
  unfold sum_109
  simp
  rfl

theorem le_one_iff_order_nonneg_2 (γ : Γ) (h : eta_100 γ = 0) : γ ≤ 1 ↔ 0 ≤ sum_109 γ := by
  rcases eq_or_ne γ 0 with rfl | hγ
  · simp [sum_109]
  obtain ⟨x, rfl⟩ := WithZero.ne_zero_iff_exists.mp hγ
  simp only [eta_100, sum_109, WithZero.coe_ne_zero, dite_false, WithZero.unzero_coe] at h ⊢
  rw [← WithZero.coe_one, WithZero.coe_le_coe, ← Multiplicative.toAdd_le, toAdd_one,
    Prod.Lex.le_iff]
  simp only [ofLex_zero, Prod.fst_zero, Prod.snd_zero, h, lt_irrefl, true_and, false_or]
  omega


theorem derivation_base_change (K F L : Type) [Field K] [IsAlgClosed K] [CharZero K] [Field F] [Field L] [Algebra K F] [Algebra F L]
    [Algebra K L] [IsScalarTower K F L] (D : Derivation K F F) (lie_word_valuation_family : Derivation K L L)
    (hDL : ∀ g, lie_word_valuation_family (algebraMap F L g) = algebraMap F L (D g)) (u : Fin 4 → F) (a : Fin 4 → L)
    (hF : IsCurveFunctionField K F) (hD : RegularDerivation D) (hu : ∀ i, u i ≠ 0) (hu0 : u 0 = 1)
    (h_loc_14065 : four_integer_conditions K u (fun _ e => 8 ∣ e)) (ha : ∀ i, a i ^ 8 = algebraMap F L (u i))
    (hgen : Algebra.adjoin F (Set.range a) = ⊤) (v : Valuation F Γ) (wed_100 : Place_1 K v) (ht : ∃ t, sum_109 (v t) ≠ 0)
    (O : ValuationSubring L) (hO : ∀ g, algebraMap F L g ∈ O ↔ v g ≤ 1) :
    (∀ y ∈ O, lie_word_valuation_family y ∈ O) ∧ O ∈ poi_100 K L := by
  obtain ⟨v', hv', ⟨π, hπ⟩, h_loc_23247⟩ := exists_normalized_equivalent_place K F v wed_100 ht
  have hres := exists_residue_constant K F hF v' hv' ⟨π, by rw [hπ]; exact one_ne_zero⟩
  have hreg : ∀ g, v' g ≤ 1 → v' (D g) ≤ 1 := hD.reg v' hv'
  have h_loc_12522 : ∀ g, algebraMap F L g ∈ O ↔ v' g ≤ 1 := fun g => (hO g).trans (h_loc_23247 g).symm
  have hA := h_loc_14065 v' hv' ⟨π, hπ⟩
  have h_loc_9582 : ∀ i, (8 : ℤ) ∣ sum_109 (v' (u i)) := by
    intro i
    have hi : (8 : ℤ) ∣ sum_109 (v' (u i)) - sum_109 (n746359 v' u) := hA i
    have h0 : (8 : ℤ) ∣ sum_109 (v' (u 0)) - sum_109 (n746359 v' u) := hA 0
    rw [hu0, map_one, order_one_9, zero_sub, dvd_neg] at h0
    simpa using dvd_add hi h0
  obtain ⟨b, hb, hy⟩ := uniformizer_residue_lift K F L v' hv' π hπ hres u hu h_loc_9582 a ha hgen O h_loc_12522
  have hH := fun z hz => derivation_restriction_formula K F L D lie_word_valuation_family hDL v' hv' hreg O h_loc_12522 b hb z hz
  have h_loc_52 : ∀ s : L, O.valuation s = 1 → s ≠ 0 ∧ s⁻¹ ∈ O := by
    intro s hs
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    refine ⟨hs0, ?_⟩
    rw [← O.valuation_le_one_iff, map_inv₀, hs, inv_one]
  have hconst : ∀ c : K, algebraMap K L c ∈ O := by
    intro c
    rw [IsScalarTower.algebraMap_apply K F L, h_loc_12522, le_one_iff_order_nonneg_2 _ (hv'.1 _), hv'.2 c]
  have h_lt_814 : O.valuation (algebraMap F L π) < 1 := by
    have hle : v' π ≤ 1 := (le_one_iff_order_nonneg_2 _ (hv'.1 π)).2 (by rw [hπ]; norm_num)
    have h_loc_6046 : v' π ≠ 1 := by
      intro h; rw [h, order_one_9] at hπ; exact zero_ne_one hπ
    have uniformizer_ne_zero_1 : π ≠ 0 := by rintro rfl; rw [map_zero] at hπ; simp [sum_109] at hπ
    refine lt_of_le_of_ne ((O.valuation_le_one_iff _).2 ((h_loc_12522 π).2 hle)) fun h => h_loc_6046 ?_
    have hinv : v' π⁻¹ ≤ 1 := by
      rw [← h_loc_12522, map_inv₀, ← O.valuation_le_one_iff, map_inv₀, h, inv_one]
    have h1 : v' π * v' π⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ uniformizer_ne_zero_1, map_one]
    refine le_antisymm hle ?_
    calc (1 : Γ) = v' π * v' π⁻¹ := h1.symm
      _ ≤ v' π * 1 := mul_le_mul_right hinv _
      _ = v' π := mul_one _
  have h_loc_5683 : ∀ z ∈ Subring.closure
      ({x : L | ∃ g : F, v' g ≤ 1 ∧ x = algebraMap F L g} ∪ Set.range b),
      ∃ c : K, O.valuation (z - algebraMap K L c) < 1 := by
    intro z hz
    obtain ⟨c, z', s', hz', -, hs', he⟩ := uniformizer_residue_expansion_1 K F L v' hv' π hπ hres O h_loc_12522 b hb z hz
    refine ⟨c, ?_⟩
    have h_mem_991 := (hH z' hz').1
    have polynomial_span_condition_holds := congrArg O.valuation he
    rw [map_mul, map_mul, hs', mul_one] at polynomial_span_condition_holds
    rw [polynomial_span_condition_holds]
    calc O.valuation (algebraMap F L π) * O.valuation z'
        ≤ O.valuation (algebraMap F L π) * 1 :=
          mul_le_mul_right ((O.valuation_le_one_iff _).2 h_mem_991) _
      _ = O.valuation (algebraMap F L π) := mul_one _
      _ < 1 := h_lt_814
  refine ⟨fun y h_mem_1530 => ?_, hconst, fun y h_mem_1530 => ?_⟩
  · obtain ⟨z, s, hz, hs, intermediate_field_valuation_condition_holds_3, uniform_points_of_torsion_orbit_sum⟩ := hy y h_mem_1530
    obtain ⟨-, hDz⟩ := hH z hz
    obtain ⟨-, hDs⟩ := hH s hs
    obtain ⟨hs0, hsi⟩ := h_loc_52 s intermediate_field_valuation_condition_holds_3
    have hlo_117 : lie_word_valuation_family y = (lie_word_valuation_family z - y * lie_word_valuation_family s) * s⁻¹ := by
      rw [← uniform_points_of_torsion_orbit_sum, Derivation.leibniz, smul_eq_mul, smul_eq_mul, add_sub_cancel_left, mul_comm s,
        mul_assoc, mul_inv_cancel₀ hs0, mul_one]
    rw [hlo_117]
    exact mul_mem (sub_mem hDz (mul_mem h_mem_1530 hDs)) hsi
  · obtain ⟨z, s, hz, hs, intermediate_field_valuation_condition_holds_3, uniform_points_of_torsion_orbit_sum⟩ := hy y h_mem_1530
    obtain ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, hcz⟩ := h_loc_5683 z hz
    obtain ⟨cs, hcs⟩ := h_loc_5683 s hs
    have h_loc_15935 : cs ≠ 0 := by
      rintro rfl
      rw [map_zero, sub_zero, intermediate_field_valuation_condition_holds_3] at hcs
      exact lt_irrefl _ hcs
    refine ⟨prime_dvd_of_deriv_eq_zero_of_residue_eq_zero / cs, ?_⟩
    have eva_108 : algebraMap K L cs ≠ 0 := (map_ne_zero _).2 h_loc_15935
    have e : algebraMap K L prime_dvd_of_deriv_eq_zero_of_residue_eq_zero / algebraMap K L cs * algebraMap K L cs = algebraMap K L prime_dvd_of_deriv_eq_zero_of_residue_eq_zero :=
      div_mul_cancel₀ _ eva_108
    have hlo_102 : (y - algebraMap K L (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero / cs)) * s =
        (z - algebraMap K L prime_dvd_of_deriv_eq_zero_of_residue_eq_zero) - algebraMap K L (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero / cs) * (s - algebraMap K L cs) := by
      rw [← uniform_points_of_torsion_orbit_sum, map_div₀]
      linear_combination -e
    have h_le_6051 := congrArg O.valuation hlo_102
    rw [map_mul, intermediate_field_valuation_condition_holds_3, mul_one] at h_le_6051
    rw [h_le_6051]
    refine lt_of_le_of_lt (Valuation.map_sub _ _ _) (max_lt hcz ?_)
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (hconst _))) hcs

theorem kahler_lift_integral (K L : Type) [Field K] [Field L] [Algebra K L] (lie_word_valuation_family : Derivation K L L)
    (ω : Ω[L⁄K]) (hω : ω ∈ joint_arithmetic_bounds K L) (O : ValuationSubring L)
    (hc : ∀ c : K, algebraMap K L c ∈ O) (hO : ∀ y ∈ O, lie_word_valuation_family y ∈ O) :
    lie_word_valuation_family.liftKaehlerDifferential ω ∈ O := by
  simp only [joint_arithmetic_bounds, Submodule.mem_iInf] at hω
  have h := hω O hc
  clear hω
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨c, h_mem_1318, u, h_mem_540, rfl⟩ := hx
    rw [LinearMap.map_smul, Derivation.liftKaehlerDifferential_comp_D, smul_eq_mul]
    exact mul_mem h_mem_1318 (hO u h_mem_540)
  | zero => rw [map_zero]; exact zero_mem O
  | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
  | smul a x _ hx =>
    rw [← algebraMap_smul L a x, LinearMap.map_smul, smul_eq_mul]
    exact mul_mem (hc a) hx

theorem constant_mem_valuation_subring_1 (K L : Type) [Field K] [Field L] [Algebra K L] (lie_word_valuation_family : Derivation K L L)
    (hinj : ∀ ω : Ω[L⁄K], lie_word_valuation_family.liftKaehlerDifferential ω = 0 → ω = 0)
    (hconst : ∀ x : L, (∀ O : ValuationSubring L, (∀ c : K, algebraMap K L c ∈ O) → (∀ y ∈ O, lie_word_valuation_family y ∈ O) →
      x ∈ O) → ∃ c : K, x = algebraMap K L c) :
    prime_matrix_condition_of_siegel_geometry K L ≤ 1 := by
  classical
  let φ : joint_arithmetic_bounds K L →ₗ[K] L :=
    (lie_word_valuation_family.liftKaehlerDifferential.restrictScalars K).comp (joint_arithmetic_bounds K L).subtype
  have hφ : ∀ ω, φ ω ∈ K ∙ (1 : L) := by
    intro ω
    obtain ⟨c, hc⟩ := hconst _ fun O hc hO => kahler_lift_integral K L lie_word_valuation_family ω ω.2 O hc hO
    rw [Submodule.mem_span_singleton]
    exact ⟨c, by rw [← Algebra.algebraMap_eq_smul_one]; exact hc.symm⟩
  let ψ := φ.codRestrict (K ∙ (1 : L)) hφ
  have hψ : Function.Injective ψ := by
    intro a b hab
    have hab' : lie_word_valuation_family.liftKaehlerDifferential (a : Ω[L⁄K]) = lie_word_valuation_family.liftKaehlerDifferential b :=
      congrArg Subtype.val hab
    apply Subtype.ext
    have h0 := hinj ((a : Ω[L⁄K]) - b) (by rw [map_sub]; exact sub_eq_zero.2 hab')
    exact sub_eq_zero.1 h0
  unfold prime_matrix_condition_of_siegel_geometry
  calc finrank K (joint_arithmetic_bounds K L) ≤ finrank K (K ∙ (1 : L)) :=
        LinearMap.finrank_le_finrank_of_injective hψ
    _ ≤ 1 := (finrank_span_singleton one_ne_zero).le

end exists_ring_model_of_galois_rat_func

theorem invariant_set_family_2 : SeparatingFormFamily := by
  intro K F _ _ _ _ _ D u v hC hD hu hu0 h_loc_14065 wed_100 ht
  obtain ⟨L, _, _, _, _, a, hfin, hgen, ha, hL⟩ := exists_ring_model_of_galois_rat_func.exists_finite_extension_tuple K F hC u
  obtain ⟨lie_word_valuation_family, hDL⟩ := exists_ring_model_of_galois_rat_func.exists_extension_derivation_1 K F L D
  obtain ⟨t0, exc_101, h_loc_12523⟩ := hC.1
  have h_loc_9617 : lie_word_valuation_family (algebraMap F L t0) ≠ 0 := by
    rw [hDL]
    intro h
    have h' : D t0 = 0 := (algebraMap F L).injective (by rw [h, map_zero])
    obtain ⟨c, hc⟩ := hD.ker t0 h'
    exact exc_101 (hc ▸ isAlgebraic_algebraMap c)
  have hinj := exists_ring_model_of_galois_rat_func.derivation_on_function_field_tower K F L t0 h_loc_12523 lie_word_valuation_family h_loc_9617
  have hK : ∀ (w : Valuation F Γ), Place_1 K w → (∃ t, sum_109 (w t) ≠ 0) → ∀ O : ValuationSubring L,
      (∀ g, algebraMap F L g ∈ O ↔ w g ≤ 1) → (∀ y ∈ O, lie_word_valuation_family y ∈ O) ∧ O ∈ poi_100 K L :=
    fun w hw hlo_166 O hO => exists_ring_model_of_galois_rat_func.derivation_base_change K F L D lie_word_valuation_family hDL u a hC hD hu hu0 h_loc_14065 ha hgen w hw hlo_166 O hO
  refine ⟨L, inferInstance, inferInstance, IsScalarTower.toAlgHom K F L, a, hL, ?_,
    fun i => by simpa using ha i, ?_⟩
  · refine exists_ring_model_of_galois_rat_func.constant_mem_valuation_subring_1 K L lie_word_valuation_family hinj fun x hx => ?_
    refine exists_ring_model_of_galois_rat_func.constant_of_bounded_at_all_places K F L (fun g hg => hD.const g hg) x fun w hw hlo_166 O hO => ?_
    exact hx O (hK w hw hlo_166 O hO).2.1 (hK w hw hlo_166 O hO).1
  · obtain ⟨O, hO⟩ := exists_ring_model_of_galois_rat_func.exists_valuation_subring_extension_2 F L v
    exact ⟨O, (hK v wed_100 ht O hO).2, fun g => by simpa using hO g⟩

end w_arith.LevelSeven_1.ExplicitInequalities_1
