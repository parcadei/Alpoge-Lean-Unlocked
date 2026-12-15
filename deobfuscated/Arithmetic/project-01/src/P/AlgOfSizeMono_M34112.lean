module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617
import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype
open scoped Nat

variable {g M : ℕ}

private theorem smooth_of_compatible_ring_equiv {A₁ A₂ B₁ B₂ : Type} [CommRing A₁] [CommRing A₂] [CommRing B₁] [CommRing B₂]
    [Algebra A₁ B₁] [Algebra A₂ B₂] (e : A₁ ≃+* A₂) (f : B₁ ≃+* B₂)
    (hf : ∀ a, f (algebraMap A₁ B₁ a) = algebraMap A₂ B₂ (e a)) [Algebra.Smooth A₁ B₁] :
    Algebra.Smooth A₂ B₂ := by
  let _ : Algebra A₂ A₁ := e.symm.toRingHom.toAlgebra
  let _ : Algebra A₂ B₁ := ((algebraMap A₁ B₁).comp e.symm.toRingHom).toAlgebra
  have : IsScalarTower A₂ A₁ B₁ := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e' : A₂ ≃ₐ[A₂] A₁ := AlgEquiv.ofRingEquiv (f := e.symm) fun _ => rfl
  have : Algebra.Smooth A₂ A₁ :=
    { formallySmooth := Algebra.FormallySmooth.of_equiv e'
      finitePresentation := Algebra.FinitePresentation.equiv e' }
  have : Algebra.Smooth A₂ B₁ := Algebra.Smooth.comp A₂ A₁ B₁
  exact Algebra.Smooth.of_equiv (AlgEquiv.ofRingEquiv (f := f) fun a => by
    change f (algebraMap A₁ B₁ (e.symm a)) = _
    rw [hf, RingEquiv.apply_symm_apply])

private theorem algebra_equiv_of_equal_range {K A₁ A₂ : Type} [Field K] [CommRing A₁] [CommRing A₂] [Algebra A₁ K]
    [Algebra A₂ K] (h₁ : Function.Injective (algebraMap A₁ K)) (h₂ : Function.Injective (algebraMap A₂ K))
    (hr : ∀ x : K, (∃ a, algebraMap A₁ K a = x) ↔ ∃ b, algebraMap A₂ K b = x) (S : Set K)
    (hs : Algebra.Smooth A₁ (Algebra.adjoin A₁ S)) : Algebra.Smooth A₂ (Algebra.adjoin A₂ S) := by
  choose toB h_arg_7074 using fun a : A₁ => (hr (algebraMap A₁ K a)).1 ⟨a, rfl⟩
  choose toA h_arg_1914 using fun b : A₂ => (hr (algebraMap A₂ K b)).2 ⟨b, rfl⟩
  let e : A₁ ≃+* A₂ :=
    { toFun := toB
      invFun := toA
      left_inv := fun a => h₁ (by rw [h_arg_1914, h_arg_7074])
      right_inv := fun b => h₂ (by rw [h_arg_7074, h_arg_1914])
      map_mul' := fun a b => h₂ (by rw [h_arg_7074, map_mul, map_mul, h_arg_7074, h_arg_7074])
      map_add' := fun a b => h₂ (by rw [h_arg_7074, map_add, map_add, h_arg_7074, h_arg_7074]) }
  have hR : Set.range (algebraMap A₁ K) = Set.range (algebraMap A₂ K) := Set.ext fun y => hr y
  have hS : ∀ x : K, x ∈ Algebra.adjoin A₁ S ↔ x ∈ Algebra.adjoin A₂ S := fun x => by
    rw [Algebra.mem_adjoin_iff, Algebra.mem_adjoin_iff, hR]
  let f : Algebra.adjoin A₁ S ≃+* Algebra.adjoin A₂ S :=
    { toFun := fun x => ⟨x, (hS x).1 x.2⟩
      invFun := fun x => ⟨x, (hS x).2 x.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  exact smooth_of_compatible_ring_equiv e f fun a => Subtype.ext (h_arg_7074 a).symm

private theorem aeval_int_mem_subring_closure {σ K : Type} [CommRing K] (v : σ → K) (F : MvPolynomial σ ℤ) :
    aeval v F ∈ Subring.closure (Set.range v) := by
  induction F using MvPolynomial.induction_on with
  | C n => rw [aeval_C, algebraMap_int_eq, eq_intCast]; exact intCast_mem _ n
  | add p q hp hq => rw [map_add]; exact add_mem hp hq
  | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (Subring.subset_closure ⟨i, rfl⟩)

private theorem period_fraction_map_eq_aeval (T : FramedConeData g M) (F : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) :
    period_fraction_map g (T.ρ F) = aeval (fun l => period_fraction_map g (T.ρ (X l))) F := by
  have h : (period_fraction_map g).comp T.ρ =
      (aeval fun l => period_fraction_map g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).toRingHom :=
    MvPolynomial.ringHom_ext (fun n => RingHom.congr_fun (RingHom.ext_int (((period_fraction_map g).comp T.ρ).comp C)
      ((aeval fun l => period_fraction_map g (T.ρ (X l)) : MvPolynomial _ ℤ →ₐ[ℤ] period_scalar_algebra g).toRingHom.comp C)) n)
      (fun l => (aeval_X (fun l => period_fraction_map g (T.ρ (X l))) l).symm)
  exact RingHom.congr_fun h F

private theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (h : a ≤ b)
    (hx : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨H, hH, hb, he⟩ := hx
  exact ⟨H, hH, (bombieri_lang_height_conjecture_holds_1 _ (Option τ) a b H H).1 h hb, he⟩

theorem period_scalar_algebra_condition_1 {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ} {T : FramedConeData g M} (hL : polynomial_level_condition g M)
    (hs : FramedConeSizeBound T s) {N : ℕ} (lie_103 : 0 < N) (hN : (G^[10] s)! ∣ N) (k : Fin T.r) :
    coordinate_tuple_condition_1 (T.polynomial_level_index_type N k) (period_scalar_of_rank_data_1 (g := g) M) := by
  classical
  obtain ⟨-, hM, h4, -, ht, -⟩ := hL
  have h2 : 2 ∣ M := (by norm_num : (2 : ℕ) ∣ 4).trans h4
  obtain ⟨⟨h_loc_2020, -⟩, -, h_loc_19244⟩ := hA
  have h_loc_22492 : Pol_100.is_adapted_family G := h_loc_2020.2.1
  have hSA : smooth_at_level_of_formally_smooth G := h_loc_19244.2.2.2.1
  have h_le_3485 : ∀ b, b + 2 ≤ G b := fun b => (Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b)
  have local_valuation_transfer_of_variable_family : id ≤ G := fun b => (Nat.le_add_right b 2).trans (h_le_3485 b)
  have exists_strip_exp_power : Monotone fun n => G^[n] s := fun i j hij => Function.monotone_iterate_of_id_le local_valuation_transfer_of_variable_family hij s
  have hs1 : 1 ≤ s := by have := hs.level; omega
  have h_le_7418 : G s ≤ G^[10] s := exists_strip_exp_power (by norm_num : 1 ≤ 10)
  have differential_eq : G (G s) ≤ G^[10] s := exists_strip_exp_power (by norm_num : 2 ≤ 10)
  have hfac : (s + 2)! ∣ N := (Nat.factorial_dvd_factorial ((h_le_3485 s).trans h_le_7418)).trans hN
  have h_loc_7281 : 2 * T.N₀ ∣ N := by
    have h1 : s ! * 2 ∣ (s + 2)! := Nat.factorial_mul_factorial_dvd_factorial_add s 2
    have h3 : T.N₀ * 2 ∣ s ! * 2 := mul_dvd_mul_right hs.deg_101.2.2.2.2 2
    rw [mul_comm]
    exact h3.trans (h1.trans hfac)
  have h_loc_12661 : (G (G s))! ∣ N := (Nat.factorial_dvd_factorial differential_eq).trans hN
  obtain ⟨τ, _, y, hy, extended_function_family⟩ := hs.sized
  let E : FinitelyIndexedField := FinitelyIndexedField.mk (period_scalar_algebra g) τ y hy
  have h_loc_7246 : E.Inv_100 s (derivation_minor_term T) := extended_function_family
  have hN' : (N : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 lie_103.ne'
  have h_le_4882 : period_fraction_map g (T.ρ (T.ch k)) ≠ 0 := T.cone_coordinate_ne_zero k
  have h_loc_21700 : algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) = period_fraction_map g (T.ρ (T.ch k)) :=
    rfl
  have h_loc_21108 := period_fraction_map_eq_aeval T
  have hx : ∀ l, Alg_102 s E.y (period_fraction_map g (T.ρ (X l))) := fun l => h_loc_7246.2.2 (.inl l)
  have hB1 : Bounded_1 s (1 : MvPolynomial (T.cone.θ ⊕ T.cone.η) ℤ) := by
    simpa using (bombieri_lang_height_conjecture_holds_1 _ (T.cone.θ ⊕ T.cone.η) s s 0 0).2.2.2.1 1 (by simpa using Nat.one_le_two_pow)
  have hBX : ∀ (σ : Type) (i : σ), Bounded_1 s (X i : MvPolynomial σ ℤ) := fun σ i =>
    (bombieri_lang_height_conjecture_holds_1 σ σ 1 s (X i) 0).1 hs1 ((bombieri_lang_height_conjecture_holds_1 σ σ 1 s 0 0).2.2.1 i)
  let w : Option (T.cone.θ ⊕ T.cone.η) → period_scalar_algebra g :=
    fun o => o.elim (period_fraction_map g (T.ρ (T.ch k)))⁻¹ fun l => period_fraction_map g (T.ρ (X l))
  have h_loc_17994 : ∀ o, Alg_102 (G s) E.y (w o) := by
    rintro (_ | l)
    · refine (h_loc_22492 E s (T.cone.θ ⊕ T.cone.η)).1 _ _ hx ⟨1, T.ch k, hB1, hs.filtered_piece_le_homogeneous_image.2.2.1 k, ?_, ?_⟩
      · rw [← h_loc_21108]; exact h_le_4882
      · rw [← h_loc_21108, map_one]; exact mul_inv_cancel₀ h_le_4882
    · exact alg_111 (local_valuation_transfer_of_variable_family s) (hx l)
  have h_loc_15996 : E.Inv_100 (G s) w := by
    refine ⟨h_loc_7246.1.trans (local_valuation_transfer_of_variable_family s), ?_, h_loc_17994⟩
    have hc := h_loc_7246.2.1
    have := h_le_3485 s
    simp only [Fintype.card_option, Fintype.card_sum] at hc ⊢
    omega
  have hI : ∀ t : period_scalar_algebra g, t ∈ localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k) ↔ t ∈ generated_subring_at_level N w := by
    intro t
    constructor
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        rw [Set.mem_singleton_iff] at hu
        subst hu
        rw [T.map_character_coordinate, mul_inv]
        exact mul_mem (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨none, rfl⟩))
      | algebraMap r =>
        obtain ⟨F, rfl⟩ := Ideal.Quotient.mk_surjective r
        change period_fraction_map g (T.ρ F) ∈ _
        rw [h_loc_21108]
        refine Subring.closure_mono ?_ (aeval_int_mem_subring_closure _ F)
        rintro u ⟨l, rfl⟩
        exact Set.mem_insert_of_mem _ ⟨some l, rfl⟩
      | add u v _ _ hu wed_100 => exact add_mem hu wed_100
      | mul u v _ _ hu wed_100 => exact mul_mem hu wed_100
    · intro ht
      refine (Subring.closure_le (t := (localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k)).toSubring)).2 ?_ ht
      rintro u (rfl | ⟨o, rfl⟩)
      · have e : (N : period_scalar_algebra g)⁻¹ = algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.cone.coordinate_ring_quotient_mk (T.ch k)) *
            (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k))⁻¹ := by
          rw [T.map_character_coordinate, h_loc_21700]
          field_simp
        change (N : period_scalar_algebra g)⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k)
        rw [e]
        exact mul_mem (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rcases o with _ | l
        · have e : (period_fraction_map g (T.ρ (T.ch k)))⁻¹ = (N : period_scalar_algebra g) *
              (algebraMap T.cone.generated_field_subalgebra (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k))⁻¹ := by
            rw [T.map_character_coordinate, h_loc_21700]
            field_simp
          change (period_fraction_map g (T.ρ (T.ch k)))⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero (period_scalar_algebra g) (T.exists_denominator_of_polynomial_relation N k)
          rw [e]
          exact mul_mem (natCast_mem _ N) (Algebra.subset_adjoin rfl)
        · exact Subalgebra.algebraMap_mem _ (T.cone.coordinate_ring_quotient_mk (X l))
  have hsub : ∀ t, t ∈ generated_subring_at_level N w → t ∈ rat_adjoin_range w := fun t ht => by
    refine (Subring.closure_le (t := (rat_adjoin_range w).toSubring)).2 ?_ ht
    rintro u (rfl | ⟨o, rfl⟩)
    · have e : (N : period_scalar_algebra g)⁻¹ = algebraMap ℚ (period_scalar_algebra g) (N : ℚ)⁻¹ := by simp
      change (N : period_scalar_algebra g)⁻¹ ∈ rat_adjoin_range w
      rw [e]
      exact Subalgebra.algebraMap_mem _ _
    · exact Algebra.subset_adjoin ⟨o, rfl⟩
  have h_loc_18809 : ∀ t : period_scalar_algebra g, t ∈ index_lattice (T.polynomial_level_index_type N k) (period_scalar_algebra g) ↔ t ∈ rat_adjoin_range w := by
    intro t
    constructor
    · intro ht
      obtain ⟨n, b, hn, hb⟩ := (mem_index_lattice_iff_clear_denominator _ _).1 ht
      have hb' : (b : period_scalar_algebra g) ∈ rat_adjoin_range w := hsub _ ((hI _).1 b.2)
      have hn' : (n : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
      have e : t = algebraMap ℚ (period_scalar_algebra g) (n : ℚ)⁻¹ * (b : period_scalar_algebra g) := by
        rw [map_inv₀, map_natCast]
        change t = (n : period_scalar_algebra g)⁻¹ * algebraMap (T.polynomial_level_index_type N k) (period_scalar_algebra g) b
        rw [← hb]
        field_simp
      rw [e]
      exact mul_mem (Subalgebra.algebraMap_mem _ _) hb'
    · intro ht
      induction ht using Algebra.adjoin_induction with
      | mem u hu =>
        obtain ⟨o, rfl⟩ := hu
        exact Subalgebra.algebraMap_mem (index_lattice (T.polynomial_level_index_type N k) (period_scalar_algebra g))
          (⟨w o, (hI _).2 (Subring.subset_closure (Set.mem_insert_of_mem _ ⟨o, rfl⟩))⟩ : T.polynomial_level_index_type N k)
      | algebraMap q =>
        refine (mem_index_lattice_iff_clear_denominator _ _).2 ⟨q.den, (q.num : T.polynomial_level_index_type N k), q.den_pos, ?_⟩
        rw [map_intCast, eq_ratCast, Rat.cast_def]
        have hd : (q.den : period_scalar_algebra g) ≠ 0 := Nat.cast_ne_zero.2 q.den_pos.ne'
        field_simp
      | add u v _ _ hu wed_100 => exact add_mem hu wed_100
      | mul u v _ _ hu wed_100 => exact mul_mem hu wed_100
  obtain ⟨integer_matrix_family_condition⟩ := T.nonempty_period_coefficient_algebra lie_103 h_loc_7281 k
  obtain ⟨P, hP, -⟩ := integer_matrix_family_condition.exists_period_derivation_model hM h2
  intro c
  have hc0 : period_scalar_of_rank_data_1 (g := g) M c ≠ 0 := characteristic_ideal_ne_zero M c
  let z : Der_100 g M → period_scalar_algebra g := fun a => period_scalar_of_rank_data_1 (g := g) M a / period_scalar_of_rank_data_1 M c
  have h_loc_4881 : E.Inv_100 (G s) z := by
    refine ⟨h_loc_7246.1.trans (local_valuation_transfer_of_variable_family s), ?_, fun a => ?_⟩
    · have hc := h_loc_7246.2.1
      have := h_le_3485 s
      simp only [Fintype.card_sum] at hc
      omega
    · refine (h_loc_22492 E s (Der_100 g M)).1 (period_scalar_of_rank_data_1 M) _ (fun a => h_loc_7246.2.2 (.inr a))
        ⟨X a, X c, hBX _ a, hBX _ c, ?_, ?_⟩
      · rw [aeval_X]; exact hc0
      · rw [aeval_X, aeval_X]
        change period_scalar_of_rank_data_1 M c * (period_scalar_of_rank_data_1 M a / period_scalar_of_rank_data_1 M c) = _
        field_simp
  have hQ := (T.period_condition_of_coordinate_derivations hM h2 ht lie_103 h_loc_7281 k P hP).1 c
  have hQ' : Algebra.Smooth (rat_adjoin_range w) (Algebra.adjoin (rat_adjoin_range w) (Set.range z)) :=
    algebra_equiv_of_equal_range Subtype.val_injective Subtype.val_injective
      (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (h_loc_18809 u).1 (ha ▸ a.2)⟩, rfl⟩,
        fun ⟨a, ha⟩ => ⟨⟨u, (h_loc_18809 u).2 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) hQ
  have int_109 := hSA E (G s) _ _ w z h_loc_15996 h_loc_4881 hQ'.formallySmooth N lie_103.ne' h_loc_12661
  exact algebra_equiv_of_equal_range Subtype.val_injective Subtype.val_injective
    (fun u => ⟨fun ⟨a, ha⟩ => ⟨⟨u, (hI u).2 (ha ▸ a.2)⟩, rfl⟩,
      fun ⟨a, ha⟩ => ⟨⟨u, (hI u).1 (ha ▸ a.2)⟩, rfl⟩⟩) (Set.range z) int_109

end w_arith.AbelianHeights_1.PolynomialRelations_11
