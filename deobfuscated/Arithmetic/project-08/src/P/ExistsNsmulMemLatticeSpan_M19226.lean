module
public import Mathlib

@[expose] public section

namespace Ari_102.Pri_101.PolynomialElimination_2.PolynomialIndependence_3
open Polynomial

section saturation
variable {A M : Type*} [CommRing A] [IsDomain A] [AddCommGroup M] [Module A M]

def exists_nsmul_mem_lattice_span (W : Submodule A M) : Submodule A M where
  carrier := {x | ∃ a : A, a ≠ 0 ∧ a • x ∈ W}
  zero_mem' := ⟨1, one_ne_zero, by simp⟩
  add_mem' := by
    rintro x y ⟨a, ha, hx⟩ ⟨b, hb, hy⟩
    refine ⟨a * b, mul_ne_zero ha hb, ?_⟩
    have : (a * b) • (x + y) = b • a • x + a • b • y := by
      rw [smul_add, smul_smul, smul_smul, mul_comm b a]
    rw [this]
    exact W.add_mem (W.smul_mem _ hx) (W.smul_mem _ hy)
  smul_mem' := by
    rintro c x ⟨a, ha, hx⟩
    exact ⟨a, ha, by rw [smul_comm]; exact W.smul_mem _ hx⟩

theorem ideal_le_lattice_closure (W : Submodule A M) : W ≤ exists_nsmul_mem_lattice_span W := fun x hx => ⟨1, one_ne_zero, by simpa using hx⟩

theorem mem_saturation_of_smul_mem {W : Submodule A M} {a : A} {x : M} (ha : a ≠ 0) (h : a • x ∈ exists_nsmul_mem_lattice_span W) : x ∈ exists_nsmul_mem_lattice_span W := by
  obtain ⟨b, hb, hx⟩ := h
  exact ⟨b * a, mul_ne_zero hb ha, by rwa [mul_smul]⟩

theorem exists_mem_saturation_of_dependent {n : ℕ} (v : ℕ → M) (h : ¬ LinearIndependent A fun i : Fin n => v i) :
    ∃ m < n, v m ∈ exists_nsmul_mem_lattice_span (Submodule.span A (Set.range fun i : Fin m => v i)) := by
  induction n with
  | zero => exact absurd linearIndependent_empty_type h
  | succ n ih =>
    by_cases hn : LinearIndependent A fun i : Fin n => v i
    · refine ⟨n, n.lt_succ_self, ?_⟩
      by_contra wed_100
      refine h ?_
      have hs : (fun i : Fin (n + 1) => v i) = Fin.snoc (fun i : Fin n => v i) (v n) := by
        funext i
        refine Fin.lastCases ?_ (fun i => ?_) i <;> simp
      rw [hs]
      refine hn.finSnoc' _ _ fun c x hx hc => ?_
      by_contra hc0
      refine wed_100 ⟨c, hc0, ?_⟩
      rw [eq_neg_of_add_eq_zero_left hc]
      exact Submodule.neg_mem _ hx
    · obtain ⟨m, hm, wed_100⟩ := ih hn
      exact ⟨m, hm.trans n.lt_succ_self, wed_100⟩

theorem iterate_mem_saturated_span (T : M →+ M) (hT : ∀ a : A, ∃ b : A, ∀ x, T (a • x) = a • T x + b • x) {x : M} {m : ℕ}
    (hm : T^[m] x ∈ exists_nsmul_mem_lattice_span (Submodule.span A (Set.range fun i : Fin m => T^[i] x))) (k : ℕ) :
    T^[k] x ∈ exists_nsmul_mem_lattice_span (Submodule.span A (Set.range fun i : Fin m => T^[i] x)) := by
  set W := Submodule.span A (Set.range fun i : Fin m => T^[i] x) with hW
  have hle : ∀ i ≤ m, T^[i] x ∈ exists_nsmul_mem_lattice_span W := fun i hi => by
    rcases hi.lt_or_eq with hi | rfl
    · exact ideal_le_lattice_closure W (Submodule.subset_span ⟨⟨i, hi⟩, rfl⟩)
    · exact hm
  have hlo_136 : ∀ z ∈ W, T z ∈ exists_nsmul_mem_lattice_span W := fun z hz => by
    induction hz using Submodule.span_induction with
    | mem z hz =>
      obtain ⟨i, rfl⟩ := hz
      have := hle (i + 1) i.2
      rwa [Function.iterate_succ_apply'] at this
    | zero => simp
    | add y z _ _ hy hz => rw [map_add]; exact (exists_nsmul_mem_lattice_span W).add_mem hy hz
    | smul a z hz' hz =>
      obtain ⟨b, hb⟩ := hT a
      rw [hb]
      exact (exists_nsmul_mem_lattice_span W).add_mem ((exists_nsmul_mem_lattice_span W).smul_mem _ hz) ((exists_nsmul_mem_lattice_span W).smul_mem _ (ideal_le_lattice_closure W hz'))
  have h_exists_135 : ∀ z ∈ exists_nsmul_mem_lattice_span W, T z ∈ exists_nsmul_mem_lattice_span W := fun z hz => by
    obtain ⟨a, ha, h_loc_21498⟩ := id hz
    obtain ⟨b, hb⟩ := hT a
    have h1 := hlo_136 _ h_loc_21498
    rw [hb] at h1
    exact mem_saturation_of_smul_mem ha ((Submodule.add_mem_iff_left _ ((exists_nsmul_mem_lattice_span W).smul_mem b hz)).1 h1)
  induction k with
  | zero => exact hle 0 m.zero_le
  | succ k ih => rw [Function.iterate_succ_apply']; exact h_exists_135 _ ih

theorem card_le_of_independent_mem_saturated_span {m n : ℕ} {v : Fin m → M} {w : Fin n → M} (hw : LinearIndependent A w)
    (h : ∀ i, w i ∈ exists_nsmul_mem_lattice_span (Submodule.span A (Set.range v))) : n ≤ m := by
  classical
  choose a ha haw using h
  have hli : LinearIndependent A fun i => a i • w i := by
    rw [Fintype.linearIndependent_iff] at hw ⊢
    intro g hg i
    have := hw (fun i => g i * a i) (by simpa [mul_smul] using hg) i
    exact (mul_eq_zero.1 this).resolve_right (ha i)
  have h1 := linearIndependent_le_span_aux' _ hli (Set.range v) (by rintro _ ⟨i, rfl⟩; exact haw i)
  have h2 := Fintype.card_range_le v
  simp only [Fintype.card_fin] at h1 h2
  exact h1.trans (by convert h2)
end saturation

section polynomial
variable {A : Type*} [CommRing A]

structure IndicatorDecomposition (T : A[X] →+ A[X]) : Prop where
  mul : ∀ f g, T (f * g) = f * T g + g * T f
  const : ∀ a, ∃ b, T (C a) = C b
  var : ∃ c, T X = C c

variable {T : A[X] →+ A[X]}

theorem IndicatorDecomposition.smul (h : IndicatorDecomposition T) (a : A) : ∃ b : A, ∀ f, T (a • f) = a • T f + b • f := by
  obtain ⟨b, hb⟩ := h.const a
  exact ⟨b, fun f => by rw [smul_eq_C_mul, smul_eq_C_mul, smul_eq_C_mul, h.mul, hb, mul_comm f]⟩

theorem IndicatorDecomposition.nat_degree_image_pow_le (h : IndicatorDecomposition T) (k : ℕ) : (T (X ^ k)).natDegree ≤ k := by
  induction k with
  | zero =>
    obtain ⟨b, hb⟩ := h.const 1
    rw [pow_zero, ← C_1, hb, natDegree_C]
  | succ k ih =>
    obtain ⟨c, hc⟩ := h.var
    rw [pow_succ, h.mul, hc]
    refine natDegree_add_le_of_degree_le ?_ ?_
    · exact (natDegree_mul_C_le _ _).trans ((natDegree_X_pow_le k).trans k.le_succ)
    · refine natDegree_mul_le.trans ?_
      have := natDegree_X_le (R := A)
      omega

theorem IndicatorDecomposition.minpoly_nat_degree_le_of_size (h : IndicatorDecomposition T) (f : A[X]) : (T f).natDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_range_C_mul_X_pow, map_sum]
  refine natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
  have hk' : k ≤ f.natDegree := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
  obtain ⟨b, hb⟩ := h.smul (f.coeff k)
  rw [← smul_eq_C_mul, hb]
  refine natDegree_add_le_of_degree_le ?_ ?_
  · exact (natDegree_smul_le _ _).trans ((h.nat_degree_image_pow_le k).trans hk')
  · exact (natDegree_smul_le _ _).trans ((natDegree_X_pow_le k).trans hk')

theorem IndicatorDecomposition.nat_degree_iterate_le (h : IndicatorDecomposition T) (f : A[X]) (i : ℕ) : (T^[i] f).natDegree ≤ f.natDegree := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply']; exact (h.minpoly_nat_degree_le_of_size _).trans ih

theorem linear_combination_eq_sum_monomials {d : ℕ} {v : Fin (d + 1) → A[X]} (wed_100 : ∀ i, (v i).natDegree ≤ d) (g : Fin (d + 1) → A) :
    ∑ i, g i • v i =
      ∑ k : Fin (d + 1), monomial k (Matrix.vecMul g (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k) k) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.of_apply, map_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  conv_lhs => rw [(v i).as_sum_range' (d + 1) (Nat.lt_succ_of_le (wed_100 i)), Finset.sum_range, Finset.smul_sum]
  simp [smul_monomial]

theorem det_mem_polynomial_span {d : ℕ} {v : Fin (d + 1) → A[X]} (wed_100 : ∀ i, (v i).natDegree ≤ d) :
    ∃ g : Fin (d + 1) → A, C (Matrix.of fun i k : Fin (d + 1) => (v i).coeff k).det = ∑ i, g i • v i := by
  set M : Matrix (Fin (d + 1)) (Fin (d + 1)) A := Matrix.of fun i k : Fin (d + 1) => (v i).coeff k with hM
  refine ⟨M.adjugate 0, ?_⟩
  rw [linear_combination_eq_sum_monomials wed_100, ← hM]
  have h (k : Fin (d + 1)) : Matrix.vecMul (M.adjugate 0) M k = if 0 = k then M.det else 0 := by
    have := congrFun (congrFun (Matrix.adjugate_mul M) 0) k
    rw [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero] at this
    exact this
  simp only [h]
  rw [Fin.sum_univ_succ]
  simp [(Fin.succ_ne_zero _).symm]

variable [IsDomain A] {p : ℕ} [Fact p.Prime] [CharP A p]

theorem linear_independent_iterate_derivative {f : A[X]} (hf : f ≠ 0) (hp : f.natDegree < p) :
    LinearIndependent A fun i : Fin (f.natDegree + 1) => derivative^[i] f := by
  rw [Fintype.linearIndependent_iff]
  intro g hg i
  induction i using Fin.strong_induction_on with
  | _ i ih =>
  have hi : (i : ℕ) ≤ f.natDegree := Nat.lt_succ_iff.1 i.2
  have h := congrArg (fun q : A[X] => q.coeff (f.natDegree - i)) hg
  simp only [finsetSum_coeff, coeff_smul, coeff_zero, coeff_iterate_derivative] at h
  rw [Finset.sum_eq_single i] at h
  · rw [Nat.sub_add_cancel hi, smul_eq_mul, nsmul_eq_mul, mul_eq_zero, mul_eq_zero] at h
    rcases h with h | h | h
    · exact h
    · rw [CharP.cast_eq_zero_iff A p] at h
      have hd := h.trans (Dvd.intro_left _ (Nat.factorial_mul_descFactorial hi))
      exact absurd (((Fact.out : p.Prime).dvd_factorial).1 hd) (not_le.2 hp)
    · exact absurd h (mt leadingCoeff_eq_zero.1 hf)
  · intro j _ hj
    rcases lt_or_gt_of_ne hj with hj | hj
    · rw [ih j hj, zero_smul]
    · have hj' : (i : ℕ) < j := hj
      rw [coeff_eq_zero_of_natDegree_lt (by omega), smul_zero, smul_zero]
  · simp

theorem IndicatorDecomposition.integral_extension_map (h : IndicatorDecomposition T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) : LinearIndependent A fun i : Fin (f.natDegree + 1) => T^[i] f := by
  by_contra h_linIndep_45
  obtain ⟨m, hm, wed_100⟩ := exists_mem_saturation_of_dependent (fun i => T^[i] f) h_linIndep_45
  have hd : (T^[p] : A[X] → A[X]) = derivative := funext hT
  refine absurd (card_le_of_independent_mem_saturated_span (v := fun i : Fin m => T^[i] f) (linear_independent_iterate_derivative hf hp) fun i => ?_)
    (not_le.2 hm)
  rw [← hd, ← Function.iterate_mul]
  exact iterate_mem_saturated_span T h.smul wed_100 _

theorem IndicatorDecomposition.derivation_complement_of_bracket (h : IndicatorDecomposition T) (hT : ∀ f, T^[p] f = derivative f) {f : A[X]} (hf : f ≠ 0)
    (hp : f.natDegree < p) :
    (Matrix.of fun i k : Fin (f.natDegree + 1) => (T^[i] f).coeff k).det ≠ 0 := by
  intro h0
  obtain ⟨g, hg, h_le_8841⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
  refine hg (funext (Fintype.linearIndependent_iff.1 (h.integral_extension_map hT hf hp) g ?_))
  rw [linear_combination_eq_sum_monomials fun i => h.nat_degree_iterate_le f i, h_le_8841]
  simp
end polynomial

end Ari_102.Pri_101.PolynomialElimination_2.PolynomialIndependence_3
