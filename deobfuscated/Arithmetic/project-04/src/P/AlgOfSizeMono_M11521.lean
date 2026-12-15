module
public import P.AbsoluteValueExtensionLaws_M72557
import P.Jump_M35996

@[expose] public section

noncomputable section
namespace w_arith.MonotoneChainCompleteness.log_height_of_extension_laws
open AbcStatement_1 NumberField Height Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.V.SchemeSetting_1
open MvPolynomial

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, ⟨hd, hc⟩, hz⟩ := hx
  exact ⟨H, hH, ⟨hd.trans h, hc.trans (Nat.pow_le_pow_right two_pos h)⟩, hz⟩

private theorem zero_alg_of_size {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (0 : K) := by
  classical
  refine ⟨X none, X_ne_zero _, ⟨by rw [totalDegree_X]; exact hg, ?_⟩, by simp⟩
  rw [support_X, Finset.sum_singleton, coeff_X]
  simpa using Nat.one_le_two_pow

private theorem alg_103 {τ K : Type} [CommRing K] (y : τ → K) {g : ℕ} (hg : 1 ≤ g) :
    Alg_102 g y (1 : K) := by
  classical
  have eva_108 : (Finsupp.single none 1 : Option τ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.mpr one_ne_zero
  have hs : (X none - 1 : MvPolynomial (Option τ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
    refine (support_sub _ _ _).trans ?_
    rw [support_X, support_one]
    intro a ha
    simp only [Finset.mem_union, Finset.mem_singleton] at ha
    simp only [Finset.mem_insert, Finset.mem_singleton]
    exact ha
  have hc1 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff (Finsupp.single none 1) = 1 := by
    rw [coeff_sub, coeff_X_same, coeff_one, ite_eq_right eva_108.symm, sub_zero]
  have hc0 : (X none - 1 : MvPolynomial (Option τ) ℤ).coeff 0 = -1 := by
    rw [coeff_sub, coeff_zero_X, coeff_one, ite_eq_left rfl, zero_sub]
  refine ⟨X none - 1, fun h => by simp [h] at hc1, ⟨?_, ?_⟩, by simp⟩
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    omega
  · rw [Finset.sum_subset hs fun a _ ha => by rw [notMem_support_iff.mp ha]; rfl,
      Finset.sum_pair eva_108, hc1, hc0]
    calc (1 : ℤ).natAbs + (-1 : ℤ).natAbs = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ g := Nat.pow_le_pow_right two_pos hg

theorem arity_le_of_height_index {g : ℕ} {P : Pair} {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) : P.n ≤ g := by
  obtain ⟨hMr, hind, -, -⟩ := hP
  have hT : Function.Injective T := Function.Injective.of_comp hind.injective
  have h0 : ∀ i, T i ≠ 0 := fun i hi => hind.transcendental i (by
    rw [Function.comp_apply, hi, P.x_zero]
    exact isAlgebraic_one)
  have hle : P.n ≤ P.M := by
    simpa using Fintype.card_le_of_injective (fun i => (T i).pred (h0 i))
      fun i j hij => hT (Fin.pred_inj.mp hij)
  omega

theorem prime_power_window_algebraic_bound {G : ℕ → ℕ} (hG : Num_100 G) (hL : Pol_100.EquivariantRadialContraction G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) (hT : GeometricAuxiliaryHypotheses.admissible_multi_index P T) {b : P.K} {u : Fin P.n → P.K}
    (hb : Alg_102 g (P.x ∘ T) b) (hu : ∀ i, Alg_102 g (P.x ∘ T) (u i)) :
    Alg_102 (G^[3] g) (P.x ∘ T) (P.der_117 u) ∧ Alg_102 (G^[4] g) (P.x ∘ T) (b * P.der_117 u) := by
  classical
  have hn := arity_le_of_height_index hP
  let E : FinitelyIndexedField := ⟨P.K, Fin P.n, P.x ∘ T, hP.2.1⟩
  have h2 : g ≤ G^[2] g := hG.le_iterate_of_growth 2 g
  have h3 : g ≤ G^[3] g := hG.le_iterate_of_growth 3 g
  have extended_function_family : ∀ j, E.Inv_100 g fun i => P.aev_100 j (E.y i) := by
    intro j
    refine ⟨by change Fintype.card (Fin P.n) ≤ g; rw [Fintype.card_fin]; exact hn,
      by rw [Fintype.card_fin]; exact hn, fun l => ?_⟩
    have hg : 1 ≤ g := by have := l.pos; omega
    change Alg_102 g (P.x ∘ T) (P.aev_100 j (P.x (T l)))
    rw [hT l j]
    split_ifs
    · exact alg_103 _ hg
    · exact zero_alg_of_size _ hg
  have hdu : ∀ i j, Alg_102 (G g) (P.x ∘ T) (P.aev_100 j (u i)) := fun i j =>
    hL.2.2.2.2.2.2.2.1 E g (P.aev_100 j) (u i) (extended_function_family j) (hu i)
  have hui : ∀ i, Alg_102 (G g) (P.x ∘ T) (u i)⁻¹ := fun i =>
    (hL.1 E g (u i) (u i) (hu i) (hu i)).2.2.2.1
  have h_loc_576 : ∀ i j, Alg_102 (G^[2] g) (P.x ∘ T) (P.aev_100 j (u i) / u i) := fun i j => by
    rw [div_eq_mul_inv, Function.iterate_succ_apply', Function.iterate_one]
    exact (hL.1 E (G g) _ _ (hdu i j) (hui i)).2.1
  have h_loc_2086 : Alg_102 (G^[3] g) (P.x ∘ T) (P.der_117 u) := by
    rw [Function.iterate_succ_apply']
    exact (hL.2.1 E (G^[2] g) (Fin P.n)).2 _ (by rw [Fintype.card_fin]; omega) fun i j => h_loc_576 i j
  refine ⟨h_loc_2086, ?_⟩
  rw [Function.iterate_succ_apply']
  exact (hL.1 E (G^[3] g) _ _ (alg_of_size_mono h3 hb) h_loc_2086).2.1

end w_arith.MonotoneChainCompleteness.log_height_of_extension_laws
