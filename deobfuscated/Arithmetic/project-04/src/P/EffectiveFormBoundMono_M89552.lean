module
public import P.ExplicitInequalities_M28577
public import P.DegreeCoeffBoundVariable_M48685

@[expose] public section

noncomputable section
namespace w_arith.log_derivative_unit_det_criterion.MatrixNormConvexity
open AbcStatement_1 NumberField Height MvPolynomial Module w_arith.V w_arith.V.EffectiveForm_1 w_arith.V.EffectiveHeightBounds w_arith.V.EffectiveHeightBounds.HeightTransfer_1 w_arith.NumberFieldProjectiveHeights w_arith.NumberFieldProjectiveHeights.bombieri_lang_height_bound_6

private theorem effective_form_bound_mono {σ : Type} {g g' : ℕ} {p : MvPolynomial σ ℤ} (h : g ≤ g') (hp : Bounded_1 g p) :
    Bounded_1 g' p :=
  ⟨hp.1.trans h, hp.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem alg_111 {τ K : Type} [CommRing K] {g g' : ℕ} {y : τ → K} {x : K} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hz⟩ := hx
  exact ⟨H, hH, effective_form_bound_mono h hb, hz⟩

private theorem quot_of_size_mono {τ K : Type} [CommRing K] {g g' : ℕ} {w : τ → K} {x : K} (h : g ≤ g')
    (hx : Quo_100 g w x) : Quo_100 g' w x := by
  obtain ⟨a, b, ha, hb, h0, he⟩ := hx
  exact ⟨a, b, effective_form_bound_mono h ha, effective_form_bound_mono h hb, h0, he⟩

private theorem reciprocal_sum_sq_log_bound {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

private theorem le_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  le_trans (by nlinarith : b ≤ (b + 2) ^ 2) (reciprocal_sum_sq_log_bound hG b)

private theorem double_le_prime_power_window {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : 2 * b ≤ G b :=
  le_trans (by nlinarith : 2 * b ≤ (b + 2) ^ 2) (reciprocal_sum_sq_log_bound hG b)

private theorem iterate_window_mono_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) {i j : ℕ} (h : i ≤ j) : G^[i] b ≤ G^[j] b := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => rw [Function.iterate_succ_apply']; exact ih.trans (le_prime_power_window_1 hG _)

private def reconstruction_field (P : Pair) (T : Fin P.n → Fin (P.M + 1)) (h : AlgebraicIndependent ℚ (P.x ∘ T)) : FinitelyIndexedField where
  K := P.K
  τ := Fin P.n
  y := P.x ∘ T
  indep := h

theorem exists_bounded_quotient_family {G G' : ℕ → ℕ} (hL : Lift G G') (exists_bihomogeneous_coordinates : Pol_100.EquivariantRadialContraction G) (global_valuation_condition_holds_1 : adapted_basis_valuation_condition G) {g : ℕ} {P : Pair}
    {T : Fin P.n → Fin (P.M + 1)} (hP : height_index_condition g P T) :
    ∃ t ≤ G' g, ∃ u : Fin t → P.K, (∀ l, Quo_100 (G' g) P.x (u l)) ∧
      (∃ ι : Fin (2 * (P.M + 1) ^ 2) → Fin t, ∀ l, u (ι l) = pair_coordinate_1 P l) ∧
      ∀ a, Alg_102 (G (G (G g))) (P.x ∘ T) a → ∃ l, u l = a := by
  classical
  have hG := hL.1
  have hMg : P.M ≤ g := le_trans (Nat.le_add_right _ _) hP.1
  set E := reconstruction_field P T hP.2.1
  have hM : P.M + 1 ≤ G (G (G g)) :=
    ((by omega : P.M + 1 ≤ g + 1).trans (by have := reciprocal_sum_sq_log_bound hG g; nlinarith : g + 1 ≤ G g)).trans
      ((le_prime_power_window_1 hG _).trans (le_prime_power_window_1 hG _))
  have hn : Fintype.card E.τ ≤ G (G (G g)) := by
    have hT : Function.Injective T := hP.2.1.injective.of_comp
    have := Fintype.card_le_of_injective T hT
    simp only [Fintype.card_fin] at this
    exact (show Fintype.card E.τ = P.n from Fintype.card_fin _).le.trans (this.trans hM)
  obtain ⟨hfin, hcard⟩ := global_valuation_condition_holds_1 E _ hn
  set s := hfin.toFinset
  have hs : s.card ≤ G (G (G (G g))) := by
    rw [← Set.ncard_eq_toFinset_card _ hfin]; exact hcard
  have extended_function_family : E.Inv_100 (G (G (G g))) P.x :=
    ⟨hn, by simpa using hM, fun l => alg_111 ((le_prime_power_window_1 hG _).trans ((le_prime_power_window_1 hG _).trans (le_prime_power_window_1 hG _)))
      (hP.2.2.1 l)⟩
  have h4 : G (G (G (G g))) ≤ G' g := (iterate_window_mono_1 hG g (by norm_num : 4 ≤ 99)).trans (hL.2 g)
  have hframe : 2 * (P.M + 1) ^ 2 ≤ G (G (G (G g))) := by
    have h1 : (P.M + 1) ^ 2 ≤ G g := le_trans (Nat.pow_le_pow_left (by omega) 2) (reciprocal_sum_sq_log_bound hG g)
    have h2 : 2 * G g ≤ G (G g) := double_le_prime_power_window hG _
    exact (by omega : 2 * (P.M + 1) ^ 2 ≤ G (G g)).trans ((le_prime_power_window_1 hG _).trans (le_prime_power_window_1 hG _))
  let u : Fin (2 * (P.M + 1) ^ 2 + s.card) → P.K :=
    Fin.append (pair_coordinate_1 P) fun i => (s.equivFin.symm i).1
  refine ⟨2 * (P.M + 1) ^ 2 + s.card, ?_, u, ?_, ⟨Fin.castAdd _, fun l => Fin.append_left _ _ l⟩, ?_⟩
  · have h5 : 2 * G (G (G (G g))) ≤ G (G (G (G (G g)))) := double_le_prime_power_window hG _
    have h_loc_21002 : G (G (G (G (G g)))) ≤ G' g := (iterate_window_mono_1 hG g (by norm_num : 5 ≤ 99)).trans (hL.2 g)
    omega
  · intro l
    refine Fin.addCases (fun i => ?_) (fun i => ?_) l
    · rw [show u (Fin.castAdd _ i) = pair_coordinate_1 P i from Fin.append_left _ _ i]
      exact quot_of_size_mono (hframe.trans h4) (quotient_size_of_pair_coordinate P i)
    · rw [show u (Fin.natAdd _ i) = (s.equivFin.symm i).1 from Fin.append_right _ _ i]
      have hmem : ((s.equivFin.symm i).1) ∈ {f | Alg_102 (G (G (G g))) E.y f} :=
        hfin.mem_toFinset.mp (s.equivFin.symm i).2
      have hgen : ((s.equivFin.symm i).1) ∈ gen P.x := by
        show _ ∈ IntermediateField.adjoin ℚ (Set.range P.x)
        rw [P.integral_comparison_eq]; exact IntermediateField.mem_top
      exact quot_of_size_mono h4 (exists_bihomogeneous_coordinates.2.2.2.2.1 E _ (Fin (P.M + 1)) P.x _ extended_function_family hmem hgen)
  · intro a ha
    have hmem : a ∈ s := hfin.mem_toFinset.mpr ha
    refine ⟨Fin.natAdd _ (s.equivFin ⟨a, hmem⟩), ?_⟩
    rw [show u (Fin.natAdd _ (s.equivFin ⟨a, hmem⟩)) = (s.equivFin.symm (s.equivFin ⟨a, hmem⟩)).1 from
      Fin.append_right _ _ _, Equiv.symm_apply_apply]

end w_arith.log_derivative_unit_det_criterion.MatrixNormConvexity
