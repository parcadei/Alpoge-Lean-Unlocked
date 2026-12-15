module

public import P.DifferentialPointConfiguration_M63776
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveHeightBounds.HeightTransfer_1
open w_arith.V.EffectiveForm_1

namespace minpoly_degree_and_coeff_size_bounds

theorem alg_111 {g g' : ℕ} (h : g ≤ g') {τ K : Type} [CommRing K] {y : τ → K} {x : K}
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hs⟩, he⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hs.trans (Nat.pow_le_pow_right two_pos h)⟩, he⟩

theorem invariant_siegel_family_mono_2 {E : FinitelyIndexedField} {g g' : ℕ} (h : g ≤ g') {ι : Type} [Fintype ι] {w : ι → E.K} (hw : E.Inv_100 g w) :
    E.Inv_100 g' w :=
  ⟨hw.1.trans h, hw.2.1.trans h, fun l => alg_111 h (hw.2.2 l)⟩

theorem bounded_var_pow {σ : Type} (j : σ) {i g : ℕ} (h : i ≤ g) :
    Bounded_1 g (MvPolynomial.X j ^ i : MvPolynomial σ ℤ) := by
  classical
  rw [MvPolynomial.X_pow_eq_monomial]
  refine ⟨?_, ?_⟩
  · rw [MvPolynomial.totalDegree_monomial _ one_ne_zero]
    simpa using h
  · simp only [MvPolynomial.support_monomial, one_ne_zero, ↓reduceIte, Finset.sum_singleton,
      MvPolynomial.coeff_monomial, Int.natAbs_one]
    exact Nat.one_le_two_pow

theorem bounded_of_variable_or_constant {σ : Type} (g : ℕ) : Bounded_1 g (1 : MvPolynomial σ ℤ) := by
  classical
  refine ⟨by simp, ?_⟩
  rw [← MvPolynomial.C_1]
  simp only [MvPolynomial.support_C, one_ne_zero, ↓reduceIte, Finset.sum_singleton, MvPolynomial.coeff_C,
    Int.natAbs_one]
  exact Nat.one_le_two_pow

theorem minpoly_nat_degree_le_of_size {G : ℕ → ℕ} (hL : Pol_100.EquivariantRadialContraction G) (E : FinitelyIndexedField) (g : ℕ) {γ : Type} [Fintype γ] {c : γ → E.K}
    {x : E.K} (hc : E.Inv_100 g c) (hx : Alg_102 g E.y x) (halg : IsAlgebraic (gen c) x) :
    (minpoly (gen c) x).natDegree ≤ G g := by
  let z : Empty → E.K := fun e => e.elim
  have hz : E.Inv_100 g z := ⟨hc.1, by simp, fun l => l.elim⟩
  have hint : IsIntegral (Algebra.adjoin (gen c) (Set.range z)) x := halg.isIntegral.tower_top
  obtain ⟨W, h_monic_17, exists_weighted_homogeneous_monic_relation, -, hW⟩ := hL.2.2.2.2.2.2.2.2.2.2.1 E g γ Empty c z x hc hz hx hint
  let e : MvPolynomial Empty (gen c) →+* gen c := (MvPolynomial.isEmptyAlgEquiv (gen c) Empty).toRingHom
  have he : (algebraMap (gen c) E.K).comp e = (MvPolynomial.aeval z).toRingHom :=
    MvPolynomial.ringHom_ext (fun r => by simp [e]) (fun i => i.elim)
  have scaled_root_bound : Polynomial.aeval x (W.map e) = 0 := by
    rw [Polynomial.aeval_def, Polynomial.eval₂_map, he]
    exact hW
  have h_loc_17476 : (W.map e).Monic := h_monic_17.map e
  calc (minpoly (gen c) x).natDegree ≤ (W.map e).natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd _ x scaled_root_bound) h_loc_17476.ne_zero
    _ = W.natDegree := h_monic_17.natDegree_map e
    _ ≤ G g := exists_weighted_homogeneous_monic_relation

theorem sum_minpoly_coeff_smul_pow_eq_neg_pow {F K : Type} [Field F] [Field K] [Algebra F K] {x : K} (hx : IsIntegral F x) :
    ∑ i : Fin (minpoly F x).natDegree, (minpoly F x).coeff i • x ^ (i : ℕ) = -x ^ (minpoly F x).natDegree := by
  have h := minpoly.aeval F x
  rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, (minpoly.monic hx).coeff_natDegree, one_smul] at h
  rw [Fin.sum_univ_eq_sum_range (fun i => (minpoly F x).coeff i • x ^ i)]
  exact eq_neg_of_add_eq_zero_left h

end minpoly_degree_and_coeff_size_bounds

open minpoly_degree_and_coeff_size_bounds in
theorem archimedean_bound_holds_1 : archimedean_bound_2 := by
  intro G G' h_le_5658 hL E g γ _ c x hc hx halg
  have hG : Num_100 G := h_le_5658.1
  have hint : IsIntegral (gen c) x := halg.isIntegral
  have hn : (minpoly (gen c) x).natDegree ≤ G g := minpoly_nat_degree_le_of_size hL E g hc hx halg
  have hsum := sum_minpoly_coeff_smul_pow_eq_neg_pow hint
  set n := (minpoly (gen c) x).natDegree with h_arg_13580
  have hg1 : g ≤ G g := (hG.weight_lt_of_boundary_bound g).le
  have hg2 : G g ≤ G (G g) := (hG.weight_lt_of_boundary_bound (G g)).le
  have h_le_1615 : G g ≤ G' g := h_le_5658.le (i := 1) le_rfl (by norm_num)
  refine ⟨hn.trans h_le_1615, ?_⟩
  have ten_101 : ∀ i ≤ n, Alg_102 (G (G g)) E.y (x ^ i) := by
    intro i hi
    refine (hL.2.1 E (G g) (Fin 1)).1 ![x] (x ^ i) (fun l => ?_) ?_
    · fin_cases l
      exact alg_111 hg1 hx
    · refine ⟨MvPolynomial.X 0 ^ i, 1, bounded_var_pow 0 (hi.trans hn), bounded_of_variable_or_constant _, by simp, by simp⟩
  have hmem : x ^ n ∈ Submodule.span (gen c) (Set.range fun i : Fin n => x ^ (i : ℕ)) := by
    refine (Submodule.mem_span_range_iff_exists_fun _).2 ⟨fun i => -(minpoly (gen c) x).coeff i, ?_⟩
    simp only [neg_smul, Finset.sum_neg_distrib, hsum, neg_neg]
  have hzf : E.Inv_100 (G (G g)) (fun i : Fin n => x ^ (i : ℕ)) :=
    ⟨hc.1.trans (hg1.trans hg2), by simpa using hn.trans hg2, fun l => ten_101 l l.2.le⟩
  obtain ⟨a, ha, hxa⟩ := hL.2.2.2.2.2.1 E (G (G g)) γ (Fin n) c (fun i : Fin n => x ^ (i : ℕ)) (x ^ n)
    (invariant_siegel_family_mono_2 (hg1.trans hg2) hc) hzf (ten_101 n le_rfl) hmem
  have hcoeff : ∀ i : Fin n, ((minpoly (gen c) x).coeff i : E.K) = -a i := by
    intro i
    have hb : ∑ j : Fin n, (⟨a j, (ha j).1⟩ : gen c) • x ^ (j : ℕ) = x ^ n := by
      rw [hxa]
      rfl
    have h0 := Fintype.linearIndependent_iff.1 (linearIndependent_pow (K := gen c) x)
      (fun j => (minpoly (gen c) x).coeff j + ⟨a j, (ha j).1⟩)
      (by rw [Finset.sum_congr rfl fun j _ => add_smul _ _ _, Finset.sum_add_distrib, hsum, hb, neg_add_cancel]) i
    have h1 := congrArg (fun t : gen c => (t : E.K)) h0
    simp only [IntermediateField.coe_add, IntermediateField.coe_zero] at h1
    exact eq_neg_of_add_eq_zero_left h1
  have h_loc_16893 : ∀ f : E.K, Alg_102 (G (G (G (G g)))) E.y f → Alg_102 (G' g) E.y f :=
    fun f hf => alg_111 (h_le_5658.le (i := 4) le_rfl (by norm_num)) hf
  have hconst : ∀ m : ℤ, m.natAbs ≤ 1 → Alg_102 (G' g) E.y (m : E.K) := fun m hm =>
    alg_111 (h_le_1615)
      ((hL.1 E g x x hx hx).2.2.2.2.2 m (hm.trans Nat.one_le_two_pow))
  intro k
  rcases lt_trichotomy k n with hk | rfl | hk
  · have := hcoeff ⟨k, hk⟩
    simp only at this
    rw [this]
    exact h_loc_16893 _ ((hL.1 E _ _ _ (ha ⟨k, hk⟩).2 (ha ⟨k, hk⟩).2).2.2.1)
  · rw [(minpoly.monic hint).coeff_natDegree]
    simpa using hconst 1 le_rfl
  · rw [Polynomial.coeff_eq_zero_of_natDegree_lt hk]
    simpa using hconst 0 (by norm_num)

end w_arith.V.EffectiveHeightBounds.HeightTransfer_1
