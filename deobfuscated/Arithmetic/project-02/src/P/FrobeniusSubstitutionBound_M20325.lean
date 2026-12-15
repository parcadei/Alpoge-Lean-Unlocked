module
public import P.PlaneInterpolationBound_M82382
public import P.LinearIndependentPowersOfTranscendenta_M49385

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateFieldArithmetic Polynomial IntermediateField Module
open scoped WithZero Polynomial.Bivariate

namespace w_arith.scalar_extension_condition_1

section h_arg_14232

variable {R S A : Type} [CommRing R] [CommRing S] [CommRing A] [Algebra R A]

private def rectangular_polynomial (N n : ℕ) (a : Fin N × Fin n → R) : R[X][Y] :=
  ∑ j : Fin n, C (∑ i : Fin N, C (a (i, j)) * X ^ (i : ℕ)) * Y ^ (j : ℕ)

private theorem aeval_aeval_eq_sum (x y : A) (N n : ℕ) (a : Fin N × Fin n → R) :
    aevalAeval x y (rectangular_polynomial N n a) =
      ∑ p, algebraMap R A (a p) * (x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)) := by
  simp [rectangular_polynomial, Fintype.sum_prod_type_right, Finset.sum_mul, mul_assoc]

private theorem map_coordinate_matrix_2 (f : R →+* S) (N n : ℕ) (a : Fin N × Fin n → R) :
    (rectangular_polynomial N n a).map (mapRingHom f) = rectangular_polynomial N n (f ∘ a) := by
  simp [rectangular_polynomial, Polynomial.map_sum]

private theorem degree_rectangular_polynomial_lt (N n : ℕ) (a : Fin N × Fin n → R) :
    (rectangular_polynomial N n a).degree < n :=
  degree_sum_fin_lt _

private theorem sum_coeff_mul_pow_eq_of_degree_lt {T : Type} [CommRing T] {r : T[X]} {m : ℕ}
    (h : r.degree < m) :
    ∑ i : Fin m, C (r.coeff i) * X ^ (i : ℕ) = r :=
  (sum_fin (fun i a => C a * X ^ i) (fun _ => by simp) h).trans (sum_C_mul_X_pow_eq r)

private theorem exists_rectangular_representation (q : R[X][Y]) {n : ℕ} (hq : q.degree < n) :
    ∃ N, q = rectangular_polynomial N n fun p => (q.coeff p.2).coeff p.1 := by
  refine ⟨q.support.sup (fun j => (q.coeff j).natDegree) + 1, ?_⟩
  have hN (j : ℕ) :
      (q.coeff j).degree < ((q.support.sup fun j => (q.coeff j).natDegree) + 1 : ℕ) := by
    by_cases hj : q.coeff j = 0
    · simp [hj]
    · refine degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.2 (Nat.lt_succ_of_le ?_))
      exact Finset.le_sup (f := fun j => (q.coeff j).natDegree) (mem_support_iff.2 hj)
  calc q = ∑ j : Fin n, C (q.coeff j) * Y ^ (j : ℕ) := (sum_coeff_mul_pow_eq_of_degree_lt hq).symm
    _ = _ := by simp only [rectangular_polynomial, sum_coeff_mul_pow_eq_of_degree_lt (hN _)]

end h_arg_14232

variable {F K k L : Type} [Field F] [Field K] [Field k] [Field L] [Algebra F K] [Algebra F k]
  [Algebra F L] [Algebra K L] [Algebra k L] [IsScalarTower F K L] [IsScalarTower F k L]
  [Algebra.IsPushout F K k L] {x y : K} {G : k[X][Y]}

theorem PlaneFunctionFieldPresentation.frobenius_substitution_bound
    (h : PlaneFunctionFieldPresentation (algebraMap K L x) (algebraMap K L y) G) {q : k[X][Y]}
    (hq : q.degree < G.natDegree) {w : K}
    (hw : aevalAeval (algebraMap K L x) (algebraMap K L y) q = algebraMap K L w) :
    ∃ q₀ : F[X][Y], q₀.map (mapRingHom (algebraMap F k)) = q ∧ aevalAeval x y q₀ = w := by
  obtain ⟨N, h_loc_10654⟩ := exists_rectangular_representation q hq
  let m : Fin N × Fin G.natDegree → K := fun p => x ^ (p.1 : ℕ) * y ^ (p.2 : ℕ)
  let u : Option (Fin N × Fin G.natDegree) → K := fun o => o.elim w m
  let c : Option (Fin N × Fin G.natDegree) → k :=
    fun o => o.elim (-1) fun p => (q.coeff p.2).coeff p.1
  have wed_100 : aevalAeval (algebraMap K L x) (algebraMap K L y) q =
      ∑ p : Fin N × Fin G.natDegree, algebraMap k L ((q.coeff p.2).coeff p.1) *
        (algebraMap K L x ^ (p.1 : ℕ) * algebraMap K L y ^ (p.2 : ℕ)) := by
    conv_lhs => rw [h_loc_10654]
    rw [aeval_aeval_eq_sum]
  have hc : ∑ i, c i • algebraMap K L (u i) = 0 := by
    rw [Fintype.sum_option]
    simp only [c, u, m, Option.elim, map_mul, map_pow, Algebra.smul_def]
    rw [← wed_100, hw, map_neg, map_one, neg_one_mul, neg_add_cancel]
  have hmem := relations_eq_span_base_change (F := F) (k := k) (L := L) u hc
  obtain ⟨a, ha, ha0⟩ :
      ∃ a : Option (Fin N × Fin G.natDegree) → F, ∑ i, a i • u i = 0 ∧ a none ≠ 0 := by
    by_contra eva_108
    push Not at eva_108
    have hle : Submodule.span k
        ((fun (a : Option (Fin N × Fin G.natDegree) → F) i => algebraMap F k (a i)) ''
          {a | ∑ i, a i • u i = 0}) ≤
        LinearMap.ker (LinearMap.proj (R := k) (φ := fun _ => k) none) := by
      rw [Submodule.span_le]
      rintro _ ⟨a, ha, rfl⟩
      simp [eva_108 a ha]
    simpa [c] using hle hmem
  set b : Fin N × Fin G.natDegree → F := fun p => -(a none)⁻¹ * a (some p)
  have hw₀ : aevalAeval x y (rectangular_polynomial N G.natDegree b) = w := by
    rw [Fintype.sum_option] at ha
    have hA : algebraMap F K (a none) ≠ 0 := by simpa using ha0
    simp only [u, m, Option.elim, Algebra.smul_def] at ha
    simp only [aeval_aeval_eq_sum, b, map_mul, map_neg, map_inv₀, neg_mul, mul_assoc,
      Finset.sum_neg_distrib, ← Finset.mul_sum]
    rw [eq_neg_of_add_eq_zero_right ha]
    field_simp
  refine ⟨rectangular_polynomial N G.natDegree b, sub_eq_zero.1 (h.eq_zero_of_degree_lt_and_eval_zero ?_ ?_), hw₀⟩
  · rw [map_coordinate_matrix_2]
    exact (degree_sub_le _ _).trans_lt (max_lt (degree_rectangular_polynomial_lt _ _ _) hq)
  · rw [map_sub, map_coordinate_matrix_2, aeval_aeval_eq_sum, hw, ← hw₀, aeval_aeval_eq_sum]
    simp [map_sum, ← IsScalarTower.algebraMap_apply]

theorem PlaneFunctionFieldPresentation.exists_supported_symplectic_reduction [Algebra.IsAlgebraic F k]
    (h : PlaneFunctionFieldPresentation (algebraMap K L x) (algebraMap K L y) G) :
    ∃ G₀ : F[X][Y], G₀.map (mapRingHom (algebraMap F k)) = G ∧ PlaneFunctionFieldPresentation x y G₀ := by
  have exists_weighted_homogeneous_monic_relation : (G - Y ^ G.natDegree).degree < (G.natDegree : WithBot ℕ) := by
    have hG := h.monic
    rw [← degree_eq_natDegree hG.ne_zero]
    exact degree_sub_lt_left (by rw [degree_X_pow, degree_eq_natDegree hG.ne_zero]) hG.ne_zero
      (by rw [hG.leadingCoeff, leadingCoeff_X_pow])
  obtain ⟨q₀, is_unit_of_matrix_base_change, hq₀⟩ :=
    h.frobenius_substitution_bound (F := F) (q := G - Y ^ G.natDegree) exists_weighted_homogeneous_monic_relation (w := -y ^ G.natDegree)
    (by rw [map_sub, h.aeval_eq_zero]; simp)
  have hinj : Function.Injective (mapRingHom (algebraMap F k)) :=
    Polynomial.map_injective _ (algebraMap F k).injective
  have hG₀ : (q₀ + Y ^ G.natDegree).map (mapRingHom (algebraMap F k)) = G := by
    simp [Polynomial.map_add, is_unit_of_matrix_base_change]
  have hx := (transcendental_algebra_map_iff (F := F) k L).1 h.transcendental
  refine ⟨_, hG₀, ⟨hx, ?_, ?_, ?_, ?_⟩⟩
  · apply hinj
    rw [← leadingCoeff_map_of_injective hinj, hG₀, h.monic.leadingCoeff, map_one]
  · rw [map_add, hq₀]
    simp
  · apply adjoin_eq_top_of_base_change (k := k) (L := L)
    rw [Set.image_pair]
    exact h.adjoin_eq_top_of_consecutive_orders
  · rw [← natDegree_map_eq_of_injective hinj, hG₀, h.natDegree_eq,
      finrank_simple_extension_base_change k L hx]

end w_arith.scalar_extension_condition_1
