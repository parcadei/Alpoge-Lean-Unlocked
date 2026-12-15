import P.EventuallyRepAeval_M46716
set_option autoImplicit false

namespace ValuedFieldExtensions_3.coordinate_valuation_1
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal
noncomputable section
variable {σ : RationalUltrascale}

theorem weight_ne_top_of_mem_adjoin {S : Set σ.Q} (h : ∀ a ∈ S, σ.recursive_weight_bound ![1, a] ≠ ⊤) {a : σ.Q} (ha : a ∈ adjoin ℚ S) : σ.recursive_weight_bound ![1, a] ≠ ⊤ := by
  have k : ∀ {a b c g : σ.Q}, σ.recursive_weight_bound ![1, a] ≠ ⊤ → σ.recursive_weight_bound ![1, b] ≠ ⊤ → g ≠ 0 → (∀ O : ValuationSubring σ.Q,
      O.valuation g * max 1 (O.valuation c) ≤ max 1 (O.valuation a) * max 1 (O.valuation b)) → σ.recursive_weight_bound ![1, c] ≠ ⊤ :=
    fun p q symmetric_shear_conjugation e => ne_top_of_le_ne_top (add_ne_top.2 ⟨p, q⟩) (σ.pair_weight_triangle_bound symmetric_shear_conjugation fun O _ => e O)
  induction ha using IntermediateField.adjoin_induction with
  | mem a ha => exact h a ha
  | algebraMap q => simpa only [map_ratCast, eq_ratCast] using (σ.projective_condition_of_base_field (q : base_field)).2.2
  | add a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) ((O.valuation.map_add a b).trans (max_le
        (le_mul_of_le_of_one_le (le_max_right _ _) (le_max_left _ _)) (le_mul_of_one_le_of_le (le_max_left _ _) (le_max_right _ _))))
  | inv a _ p =>
    rcases eq_or_ne a 0 with rfl | a0
    · rwa [_root_.inv_zero]
    exact k p p a0 fun O => by
      rw [mul_max, mul_one, map_inv₀, mul_inv_cancel₀ ((map_ne_zero _).2 a0), max_comm]
      exact le_mul_of_le_of_one_le (le_refl _) (le_max_left _ _)
  | mul a b _ _ p q =>
    exact k p q one_ne_zero fun O => by
      rw [map_one, one_mul, O.valuation.map_mul]
      exact max_le (one_le_mul (le_max_left _ _) (le_max_left _ _)) (mul_le_mul' (le_max_right _ _) (le_max_right _ _))
theorem weight_ne_top_of_mem_field (D : PairedRepresentationBounds σ) {a : σ.Q} (ha : a ∈ D.E) : σ.recursive_weight_bound ![1, a] ≠ ⊤ := weight_ne_top_of_mem_adjoin (by
  rintro _ ⟨p, rfl⟩
  exact ne_top_of_le_ne_top (D.one.trans_ne one_ne_top) (σ.weight_le_of_coordinate_inclusion
    (fun e => one_ne_zero (congrFun e 0)) (Fin.forall_fin_two.2 ⟨⟨(p.1, 0), (D.mem p.1).2.symm⟩, p, rfl⟩))) ha
theorem valuation_aeval_le {Ω ι : Type} [Field Ω] [Fintype ι] (O : ValuationSubring Ω) {G : MvPolynomial ι Ω} {t : ℕ} (h : G.IsHomogeneous t)
    (z : ι → Ω) (w : Ω) {d} (hd : ∀ α ∈ G.support, O.valuation (G.coeff α * w) ≤ d) :
    O.valuation (aeval z G * w) ≤ sup_coordinate_valuation O z ^ t * d := by
  rw [show aeval z G = eval z G from rfl, eval_eq', Finset.sum_mul]
  refine O.valuation.map_sum_le fun α a => ?_
  rw [mul_right_comm, mul_comm, map_mul, map_prod]
  refine mul_le_mul' ?_ (hd α a)
  have e : ∑ j, α j = t := (Finsupp.degree_eq_sum α).symm.trans (by_contra fun n => mem_support_iff.1 a (h.coeff_eq_zero n))
  rw [← e, ← Finset.prod_pow_eq_pow_sum]
  exact Finset.prod_le_prod fun j _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (RationalUltrascale.valuation_le_sup_coordinate O z j) _)
theorem homogeneous_power_relation {Ω τ : Type} [Field Ω] [Fintype τ] {M δ t : ℕ} {I : Ideal (OrthogonalTripotentDecomposition M Ω)} {F : Fin (M + 1) → OrthogonalTripotentDecomposition M Ω}
    {G : Fin (M + 1) → Fin (M + 1) → OrthogonalTripotentDecomposition M Ω} (hG : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ I ∧ ∀ j, (G i j).IsHomogeneous t)
    (c : τ → Ω) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {z : Fin (M + 1) → Ω} (z0 : z ≠ 0) (zero_mem_ideal : I ≤ eval_eq_zero_of_mapped_theta_vanishing Ω z)
    (O : ValuationSubring Ω) : sup_coordinate_valuation O z ^ δ ≤ sup_coordinate_valuation O fun p : τ × Fin (M + 1) => c p.1 * cont_diff_at_complex_linear_apply F z p.2 := by
  obtain ⟨k, -, e⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty fun i => O.valuation (z i)
  obtain ⟨l, analytic_at_of_local_condition⟩ := Function.ne_iff.1 z0
  have v0 : 0 < sup_coordinate_valuation O z := (zero_lt_iff.2 ((map_ne_zero _).2 analytic_at_of_local_condition)).trans_le (RationalUltrascale.valuation_le_sup_coordinate O z l)
  have e1 : z k ^ (t + δ) = ∑ j, aeval z (G k j) * cont_diff_at_complex_linear_apply F z j := by
    have : aeval z _ = 0 := zero_mem_ideal (hG k).1
    simpa only [map_sub, map_pow, map_sum, map_mul, aeval_X, sub_eq_zero, cont_diff_at_complex_linear_apply] using this
  refine le_of_mul_le_mul_left ?_ (pow_pos v0 t)
  rw [← pow_add, show sup_coordinate_valuation O z ^ (t + δ) = O.valuation (z k ^ (t + δ)) from (congrArg (· ^ _) e).trans (map_pow _ _ _).symm, e1]
  exact O.valuation.map_sum_le fun j _ => valuation_aeval_le O ((hG k).2 j) z _ fun α a => let ⟨u, hu⟩ := hc k j α a
    hu ▸ RationalUltrascale.valuation_le_sup_coordinate O (fun p : τ × Fin (M + 1) => c p.1 * cont_diff_at_complex_linear_apply F z p.2) (u, j)
theorem power_relation_bound_of_nonzero (D : FermionicVacuumRelations σ) {t : ℕ} {G : Fin (D.M + 1) → Fin (D.M + 1) → OrthogonalTripotentDecomposition D.M σ.Q}
    (hG : ∀ i, X i ^ (t + D.δ) - ∑ j, G i j * D.F j ∈ D.I ∧ ∀ j, (G i j).IsHomogeneous t) {τ : Type} [Fintype τ] {c : τ → σ.Q}
    (c0 : c ≠ 0) (hc : ∀ i j, ∀ α ∈ (G i j).support, ∃ u, (G i j).coeff α = c u) {x} (hx : x ∈ D.P) : σ.recursive_weight_bound x ≤ σ.recursive_weight_bound c := by
  obtain ⟨z, z0, zero_mem_ideal, hz⟩ := exists_ultraproduct_solution D hx (fun _ => affineHeight_1) fun _ _ z => affine_height_smul z
  obtain ⟨C, hC⟩ := σ.exists_eventual_valuation_bound z (fun p : τ × Fin (D.M + 1) => c p.1 * cont_diff_at_complex_linear_apply D.F z p.2) z0 D.δ 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one]
    exact homogeneous_power_relation hG c hc z0 zero_mem_ideal O
  have := σ.filter_weight_le_of_eventually_le (f := fun i => affineHeight_1 fun j => σ.rep (x j) i) (g := fun i => affineHeight_1 fun j => σ.rep (c j) i) (C := C)
    zero_le_one zero_le_one (by
      filter_upwards [hC, hz, eventually_all.2 fun p : τ × Fin (D.M + 1) => σ.submodule_limit_model_mul (c p.1) (cont_diff_at_complex_linear_apply D.F z p.2), σ.eventually_ne_zero_of_meromorphic_germ c0,
        σ.eventually_ne_zero_of_meromorphic_germ (mt (D.nd z zero_mem_ideal) z0)] with i h1 h2 h3 h4 h5
      rw [funext h3, affine_height_tensor h4 h5, Nat.cast_one] at h1
      linarith [mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ D.δ by exact_mod_cast D.two) (affine_height_nonneg_2 fun j => σ.rep (z j) i),
        h2.1, h2.2])
  rwa [ofReal_one, one_mul, one_mul] at this

theorem hb : has_bounded_valuation_representation := fun σ D => by
  obtain ⟨t, G, h⟩ := (iterated_ratio_analytic_criterion σ D.toFermionicVacuumRelations).2.2 D.E D.transfer_definable_iff_from_distinguished_model
  exact ⟨_, σ.recursive_weight_ne_top_of_pair (fun u : Σ p : Fin (D.M + 1) × Fin (D.M + 1), (G p.1 p.2).support =>
    (G u.1.1 u.1.2).coeff u.2) fun u => weight_ne_top_of_mem_field D (((h _).2 _).2 _), fun x => power_relation_bound_of_nonzero D.toFermionicVacuumRelations (fun i => ⟨(h i).1, fun j => ((h i).2 j).1⟩)
      (fun e => one_ne_zero (congrFun e none)) fun i j α a => ⟨some ⟨(i, j), α, a⟩, rfl⟩⟩

end
end ValuedFieldExtensions_3.coordinate_valuation_1
