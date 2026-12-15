import P.RowDependenceOrExistsInvertibleMinor_M90466
import P.AbsoluteValueExtensionLaws_M90637

section

noncomputable section
open Matrix

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
namespace exists_bounded_integral_pairing_partition

variable {s : ℕ} {Φ : Type} [Fintype Φ]

theorem rational_place_norm_some (q : Nat.Primes) (r : ℚ) : LocalArithmetic_1.rational_place_norm (some q) r = (padicNorm (q : ℕ) r :
    ℝ) := rfl

theorem integer_vector_mem_basis_closure (z : Fin s → ℤ) :
    (fun a => (z a : ℚ)) ∈ AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s))) := by
  have h : (fun a => (z a : ℚ)) = ∑ a, z a • Pi.basisFun ℚ (Fin s) a := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  rw [h]
  exact AddSubgroup.sum_mem _ fun a _ => AddSubgroup.zsmul_mem _
      (AddSubgroup.subset_closure (Set.mem_range_self a)) _

theorem rational_log_product_formula {x : ℚ} (hx : x ≠ 0) :
    (Function.support fun q : Nat.Primes => Real.log (LocalArithmetic_1.rational_place_norm (some q) x)).Finite ∧
      ∑ᶠ q : Nat.Primes, Real.log (LocalArithmetic_1.rational_place_norm (some q) x) = - Real.log |(x : ℝ)| := by
  obtain ⟨hfin, hsum, -⟩ := LocalArithmetic_1.is_surjective_mod_prime.absolute_value_extension_laws.2.2 x hx
  have hf : (Function.support
      fun q : Nat.Primes => Real.log (LocalArithmetic_1.rational_place_norm (some q) x)).Finite :=
    Set.Finite.preimage (Option.some_injective _).injOn hfin
  refine ⟨hf, ?_⟩
  rw [finsum_option (f := fun w => Real.log (LocalArithmetic_1.rational_place_norm w x)) hf] at hsum
  have h0 : LocalArithmetic_1.rational_place_norm none x = |(x : ℝ)| := rfl
  rw [h0] at hsum
  linarith

theorem alternating_galois_sum_identity [DecidableEq Φ] (ν : Φ → Fin s → ℚ) (P : Fin s → Φ → ℤ) :
    (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a).det =
      ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * row_100 ν I := by
  rw [← Matrix.det_transpose]
  have h : (Matrix.of fun a k => ∑ φ, (P k φ : ℚ) * ν φ a)ᵀ = fun k => ∑ φ, (P k φ : ℚ) • ν φ := by
    ext k a
    simp [Finset.sum_apply]
  rw [h]
  change (Matrix.detRowAlternating : (Fin s → ℚ) [⋀^Fin s]→ₗ[ℚ] ℚ).toMultilinearMap
    (fun k => ∑ φ, (P k φ : ℚ) • ν φ) = _
  rw [MultilinearMap.map_sum]
  refine Finset.sum_congr rfl fun I _ => ?_
  rw [MultilinearMap.map_smul_univ, smul_eq_mul]
  congr 1
  unfold row_100
  rw [← Matrix.det_transpose]
  rfl

end ExplicitBounds_1.CountingFieldsBounds_1.exists_bounded_integral_pairing_partition

namespace ExplicitBounds_1.CountingFieldsBounds_1
open w_arith w_arith.V w_arith.V.AlgebraicSpecialization_1
open ExplicitBounds_1.CountingFieldsBounds_1.exists_bounded_integral_pairing_partition

theorem intermediate_extension_condition_2 : exists_bounded_integral_pairing_partition := by
  classical
  intro s Φ _ ν V h1 h2
  set M : Submodule ℤ (Fin s → ℚ) := Submodule.span ℤ (Set.range ν) with hM
  have hν : ∀ φ, ν φ ∈ M := fun φ => Submodule.subset_span ⟨φ, rfl⟩
  have h_loc_3002 : M.IsLattice ℚ := by
    refine ⟨Submodule.fg_span (Set.finite_range ν), eq_top_iff.2 fun x _ => ?_⟩
    rw [← Finset.univ_sum_single x]
    refine Submodule.sum_mem _ fun a _ => ?_
    have h : Pi.single a (x a) = x a • (Pi.single a (1 : ℚ) : Fin s → ℚ) := by
      ext i
      by_cases hi : i = a
      · subst hi; simp
      · simp [hi]
    rw [h]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (h1 a))
  let h_loc_13401 := Module.Free.chooseBasis ℤ M
  let bQ := h_loc_13401.extendOfIsLattice ℚ
  have hcard : Fintype.card (Module.Free.ChooseBasisIndex ℤ M) = s := by
    have h := Module.finrank_eq_card_basis bQ
    simpa using h.symm
  let e := Fintype.equivFinOfCardEq hcard
  let b : Fin s → Fin s → ℚ := fun k => (h_loc_13401 (e.symm k) : Fin s → ℚ)
  have hb : ∀ k, b k ∈ M := fun k => (h_loc_13401 (e.symm k)).2
  have h_loc_18213 : ∀ m (hm : m ∈ M) a', ∑ k,
      ((h_loc_13401.repr ⟨m, hm⟩ (e.symm k) : ℤ) : ℚ) * b k a' = m a' := by
    intro m hm a'
    have h := congrArg (fun y : M => (y : Fin s → ℚ) a') (h_loc_13401.sum_repr ⟨m, hm⟩)
    simp only [Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, zsmul_eq_mul] at h
    rw [← h]
    exact Equiv.sum_comp e.symm (fun i => ((h_loc_13401.repr ⟨m, hm⟩ i : ℤ) : ℚ) * (h_loc_13401 i : Fin s → ℚ) a')
  let c : Fin s → Fin s → ℤ := fun a k => h_loc_13401.repr ⟨Pi.single a 1, h1 a⟩ (e.symm k)
  let r : Φ → Fin s → ℤ := fun φ k => h_loc_13401.repr ⟨ν φ, hν φ⟩ (e.symm k)
  choose P hP using fun k => (Submodule.mem_span_range_iff_exists_fun ℤ).1 (hb k)
  let pair_indexed_matrix : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => b k a
  let differential_coefficient_eval : Matrix (Fin s) (Fin s) ℚ := Matrix.of fun a k => (c a k : ℚ)
  have h_loc_13642 : differential_coefficient_eval * pair_indexed_matrixᵀ = 1 := by
    ext a a'
    have h := h_loc_18213 _ (h1 a) a'
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply, pair_indexed_matrix, differential_coefficient_eval, c,
        Matrix.one_apply]
    rw [h, Pi.single_apply]
    by_cases ha : a = a'
    · subst ha; simp
    · simp [ha, Ne.symm ha]
  have hBc : pair_indexed_matrixᵀ * differential_coefficient_eval = 1 := mul_eq_one_comm.1 h_loc_13642
  have hentry : ∀ k j, ∑ a, b k a * (c a j : ℚ) = if k = j then 1 else 0 := by
    intro k j
    have h := congrFun (congrFun hBc k) j
    simpa [Matrix.mul_apply, Matrix.one_apply, pair_indexed_matrix, differential_coefficient_eval] using h
  have dif_105 : differential_coefficient_eval.det * pair_indexed_matrix.det = 1 := by
    have h := congrArg Matrix.det h_loc_13642
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  set x := pair_indexed_matrix.det with hx
  have hx0 : x ≠ 0 := fun h => by rw [h, mul_zero] at dif_105; exact zero_ne_one dif_105
  have hgen : ∀ j φ, (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = r φ j := by
    intro j φ
    have h_le_5633 : ∀ a, ∑ k, (r φ k : ℚ) * b k a = ν φ a := h_loc_18213 _ (hν φ)
    calc (fun a => (c a j : ℚ)) ⬝ᵥ ν φ = ∑ a, (c a j : ℚ) * ∑ k, (r φ k : ℚ) * b k a := by
          simp only [dotProduct, h_le_5633]
      _ = ∑ k, (r φ k : ℚ) * ∑ a, b k a * (c a j : ℚ) := by
          simp_rw [Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => by ring
      _ = r φ j := by simp [hentry]
  have hli : LinearIndependent ℚ fun j => differential_coefficient_evalᵀ j :=
    Matrix.linearIndependent_rows_of_det_ne_zero
        (by rw [Matrix.det_transpose]; exact left_ne_zero_of_mul_eq_one dif_105)
  let b₁ := Module.Basis.mk hli (hli.span_eq_top_of_card_eq_finrank' (by simp)).ge
  have hb₁ : ∀ j, b₁ j = fun a => (c a j : ℚ) := fun j => by
    simp only [b₁, Module.Basis.coe_mk]
    rfl
  let L₁ := AddSubgroup.closure (Set.range b₁)
  let L₂ := AddSubgroup.closure (Set.range (Pi.basisFun ℚ (Fin s)))
  have hL₁ : ∀ y ∈ L₁, ∀ φ, ∃ t : ℤ, y ⬝ᵥ ν φ = t := by
    intro y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy =>
      obtain ⟨j, rfl⟩ := hy
      intro φ
      exact ⟨r φ j, by rw [hb₁, hgen]⟩
    | zero => exact fun φ => ⟨0, by simp⟩
    | add y z _ _ hy hz =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      obtain ⟨u, hu⟩ := hz φ
      exact ⟨t + u, by rw [add_dotProduct, ht, hu]; push_cast; ring⟩
    | neg y _ hy =>
      intro φ
      obtain ⟨t, ht⟩ := hy φ
      exact ⟨-t, by rw [neg_dotProduct, ht]; push_cast; ring⟩
  have H : L₁ ≤ L₂ := by
    rw [AddSubgroup.closure_le]
    rintro _ ⟨j, rfl⟩
    rw [hb₁]
    exact integer_vector_mem_basis_closure fun a => c a j
  have hidx := AddSubgroup.relIndex_eq_abs_det L₁ L₂ H b₁ (Pi.basisFun ℚ (Fin s)) rfl rfl
  have hdb : (Pi.basisFun ℚ (Fin s)).det b₁ = differential_coefficient_eval.det := by
    rw [Pi.basisFun_det_apply, ← Matrix.det_transpose differential_coefficient_eval]
    congr 1
    ext j a
    simp [hb₁, differential_coefficient_eval]
  rw [hdb, eq_inv_of_mul_eq_one_left dif_105] at hidx
  have hR : ((L₁.relIndex L₂ : ℕ) : ℝ) = |(x : ℝ)|⁻¹ := by
    have h := congrArg (fun t : ℚ => (t : ℝ)) hidx
    push_cast at h
    rw [h, abs_inv]
  have analytic_geometry : L₁.relIndex L₂ ≠ 0 := by
    intro h
    rw [h] at hR
    simp at hR
    exact hx0 (abs_eq_zero.1 (by exact_mod_cast hR.symm))
  let ι₂ : (Fin s → ℤ) → L₂ := fun y => ⟨fun a => (y a : ℚ), integer_vector_mem_basis_closure y⟩
  let Q := L₂ ⧸ L₁.addSubgroupOf L₂
  have : Finite Q := Nat.finite_of_card_ne_zero analytic_geometry
  refine ⟨Nat.card Q, fun y => Finite.equivFin Q (QuotientAddGroup.mk (ι₂ y)), ?_, ?_⟩
  · show ((L₁.relIndex L₂ : ℕ) : ℝ) ≤ Real.exp V
    rw [← Real.log_le_iff_le_exp (Nat.cast_pos.2 (Nat.pos_of_ne_zero analytic_geometry)), hR, Real.log_inv,
      ← (rational_log_product_formula hx0).2]
    have h_loc_17490 : x = ∑ I : Fin s → Φ, (∏ k, (P k (I k) : ℚ)) * row_100 ν I := by
      rw [hx, ← alternating_galois_sum_identity ν P]
      congr 1
      ext a k
      show b k a = _
      rw [← hP k]
      simp [Finset.sum_apply]
    let S := Finset.univ.filter fun I : Fin s → Φ => row_100 ν I ≠ 0
    have hS : S.Nonempty := by
      by_contra eva_108
      rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at eva_108
      apply hx0
      rw [h_loc_17490]
      exact Finset.sum_eq_zero fun I _ => by rw [not_not.1 (eva_108 (Finset.mem_univ I)), mul_zero]
    choose normalized_inverse_data_of_eval h_arg_7535 h_arg_6561 using fun q : Nat.Primes => S.exists_max_image
        (fun I => padicNorm (q : ℕ) (row_100 ν I)) hS
    have h_ne_zero_133 : ∀ q, row_100 ν (normalized_inverse_data_of_eval q) ≠ 0 := fun q => (Finset.mem_filter.1 (h_arg_7535 q)).2
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ q : Nat.Primes,
        Real.log (LocalArithmetic_1.rational_place_norm (some q) x) ≤ Real.log (LocalArithmetic_1.rational_place_norm (some q) (row_100 ν
            (normalized_inverse_data_of_eval q))) := by
      intro q
      have := Fact.mk q.2
      rw [rational_place_norm_some, rational_place_norm_some]
      have hle : padicNorm (q : ℕ) x ≤ padicNorm (q : ℕ) (row_100 ν (normalized_inverse_data_of_eval q)) := by
        rw [h_loc_17490]
        refine padicNorm.sum_le' (fun I _ => ?_) (padicNorm.nonneg _)
        rw [padicNorm.mul]
        have ha : padicNorm (q : ℕ) (∏ k, (P k (I k) : ℚ)) ≤ 1 := by
          rw [← Int.cast_prod]
          exact padicNorm.of_int _
        have hb' : padicNorm (q : ℕ) (row_100 ν I) ≤ padicNorm (q : ℕ) (row_100 ν (normalized_inverse_data_of_eval q)) := by
          by_cases hI : row_100 ν I = 0
          · rw [hI, padicNorm.zero]
            exact padicNorm.nonneg _
          · exact h_arg_6561 q I (Finset.mem_filter.2 ⟨Finset.mem_univ _, hI⟩)
        calc _ ≤ 1 * padicNorm (q : ℕ) (row_100 ν (normalized_inverse_data_of_eval q)) :=
              mul_le_mul ha hb' (padicNorm.nonneg _) zero_le_one
          _ = _ := one_mul _
      have hpos : 0 < padicNorm (q : ℕ) x :=
        lt_of_le_of_ne (padicNorm.nonneg _) fun h => hx0
            (padicNorm.zero_of_padicNorm_eq_zero h.symm)
      exact Real.log_le_log (by exact_mod_cast hpos) (by exact_mod_cast hle)
    have h_loc_16987 : (Function.support fun q : Nat.Primes => Real.log
        (LocalArithmetic_1.rational_place_norm (some q) (row_100 ν (normalized_inverse_data_of_eval q)))).Finite := by
      refine (S.finite_toSet.biUnion fun I hI
          => (rational_log_product_formula (Finset.mem_filter.1 hI).2).1).subset ?_
      intro q hq
      exact Set.mem_iUnion₂.2 ⟨normalized_inverse_data_of_eval q, h_arg_7535 q, hq⟩
    calc _ ≤ ∑ᶠ q : Nat.Primes, Real.log (LocalArithmetic_1.rational_place_norm (some q) (row_100 ν (normalized_inverse_data_of_eval q))) :=
          finsum_le_finsum (rational_log_product_formula hx0).1 h_loc_16987 exists_ad_nilpotent_eigenvector_of_row_pairings
      _ ≤ V := h2 normalized_inverse_data_of_eval h_ne_zero_133
  · intro y y' h_loc_7969 φ
    have hq := (Finite.equivFin Q).injective h_loc_7969
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨t, ht⟩ := hL₁ _ hq φ
    have key : ((-(ι₂ y) + ι₂ y' : L₂) : Fin s → ℚ) = -fun a => ((y a - y' a : ℤ) : ℚ) := by
      ext a
      simp [ι₂]
      ring
    rw [key, neg_dotProduct] at ht
    exact ⟨-t, by rw [← neg_neg ((fun a => ((y a - y' a : ℤ) : ℚ)) ⬝ᵥ ν φ), ht]; push_cast; ring⟩

end ExplicitBounds_1.CountingFieldsBounds_1
