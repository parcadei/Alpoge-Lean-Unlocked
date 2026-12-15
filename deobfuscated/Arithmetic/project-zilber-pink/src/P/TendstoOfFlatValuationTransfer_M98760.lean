import P.ScaledRootBound_M31546
import P.ExistsGeometricBoundOfGenerators_M57893

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.H.U
open Matrix Complex SiegelGeometry.scalar_extension_condition_1 SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1
open MvPolynomial (aeval eval monomial)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
open SiegelGeometry.weighted_degree_sequence_condition (eval_valuation_subring_compatibility preserves_tagged_data exi_101)
open scoped IntermediateField

def LatticeSpanningWitness (W : Finset ℕ → Prop) (n : ℕ) (b : ℝ) (𝒬 : Finset ℕ) : Prop :=
  ∃ ℱ : Finset (Finset ℕ), ℱ.card ≤ n ∧ ∑ p ∈ 𝒬 \ ℱ.sup id, Real.log p ≤ b ∧ ∀ s ∈ ℱ, W s
namespace LatticeSpanningWitness
variable {W W' : Finset ℕ → Prop} {n n' : ℕ} {b b' : ℝ} {𝒬 : Finset ℕ}
theorem tendsto_of_flat_valuation_transfer (h : W 𝒬) : LatticeSpanningWitness W 1 0 𝒬 := ⟨{𝒬}, by simp, by simp, by simpa⟩
theorem exists_bounded_local_ideal_expansion (h : ∑ p ∈ 𝒬, Real.log p ≤ b) : LatticeSpanningWitness W 0 b 𝒬 := ⟨∅, le_rfl, by simpa using h, by simp⟩
theorem mono (h : LatticeSpanningWitness W n b 𝒬) (w : ∀ s, W s → W' s) (e : n ≤ n') (f : b ≤ b') : LatticeSpanningWitness W' n' b' 𝒬 :=
  let ⟨F, x, y, z⟩ := h; ⟨F, x.trans e, y.trans f, fun s a => w s (z s a)⟩
theorem homogeneous_ideal_linear_specialization {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (n : ι → ℕ) (b : ι → ℝ) (exi_122 : ∀ i, 0 ≤ b i) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → LatticeSpanningWitness W (n i) (b i) s) : LatticeSpanningWitness W (∑ i, n i) (∑ i, b i) 𝒬 := by
  classical
  choose F x y z using fun i => show LatticeSpanningWitness W (n i) (b i) (𝒬.filter (R i)) from (𝒬.filter (R i)).eq_empty_or_nonempty.elim
    (fun e => (exists_bounded_local_ideal_expansion (by simpa [e] using exi_122 i)).mono (fun _ => id) (Nat.zero_le _) le_rfl)
    fun e => o i _ e fun p a => (Finset.mem_filter.1 a).2
  refine ⟨Finset.univ.biUnion F, Finset.card_biUnion_le.trans (Finset.sum_le_sum fun i _ => x i),
    exists_ring_model_of_galois_rat_func (fun i p => p ∈ 𝒬.filter (R i) \ (F i).sup id) b _ (fun p a => ?_) fun i s a => (Finset.sum_le_sum_of_subset_of_nonneg a
      fun p _ _ => Real.log_natCast_nonneg p).trans (y i), fun s a => let ⟨i, _, c⟩ := Finset.mem_biUnion.1 a; z i s c⟩
  obtain ⟨a, c⟩ := Finset.mem_sdiff.1 a
  exact (h p a).imp fun i d => Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨a, d⟩,
    fun e => c (Finset.sup_mono (f := id) (Finset.subset_biUnion_of_mem F (Finset.mem_univ i)) e)⟩
theorem lattice_spanning_card_mul {ι : Type} [Fintype ι] (R : ι → ℕ → Prop) (exi_122 : 0 ≤ b) (h : ∀ p ∈ 𝒬, ∃ i, R i p)
    (o : ∀ i (s : Finset ℕ), s.Nonempty → (∀ p ∈ s, R i p) → LatticeSpanningWitness W n b s) : LatticeSpanningWitness W (Fintype.card ι * n) (Fintype.card ι * b) 𝒬 := by
  simpa using homogeneous_ideal_linear_specialization R (fun _ => n) (fun _ => b) (fun _ => exi_122) h o
theorem lattice_spanning_witness_of_partition (R : ℕ → Prop) (exi_122 : 0 ≤ b) (evr_100 : 0 ≤ b') (o : ∀ s : Finset ℕ, (∀ p ∈ s, p ∈ 𝒬 ∧ R p) → ∑ p ∈ s, Real.log p ≤ b)
    (o' : ∀ s : Finset ℕ, s.Nonempty → (∀ p ∈ s, p ∈ 𝒬 ∧ ¬ R p) → LatticeSpanningWitness W n b' s) : LatticeSpanningWitness W n (b + b') 𝒬 := by
  simpa using homogeneous_ideal_linear_specialization (W := W) (𝒬 := 𝒬) (fun (t : Bool) p => cond t (p ∈ 𝒬 ∧ R p) (p ∈ 𝒬 ∧ ¬ R p)) (cond · 0 n) (cond · b b')
    (Bool.forall_bool.2 ⟨evr_100, exi_122⟩) (fun p a => (em (R p)).elim (fun r => ⟨true, a, r⟩) fun r => ⟨false, a, r⟩)
    (Bool.forall_bool.2 ⟨o', fun s _ a => exists_bounded_local_ideal_expansion (o s a)⟩)
theorem bound_of_disjoint_prime_supports (h : LatticeSpanningWitness W n b 𝒬) {B : ℝ} (constantZero_1 : 0 ≤ B) (w : ∀ s, W s → ∑ p ∈ s, Real.log p ≤ B) :
    ∑ p ∈ 𝒬, Real.log p ≤ b + n * B := by
  obtain ⟨F, x, y, z⟩ := h
  have l := fun {s t : Finset ℕ} (a : s ⊆ t) => Finset.sum_le_sum_of_subset_of_nonneg a fun p _ _ => Real.log_natCast_nonneg p
  have := exists_ring_model_of_galois_rat_func (ι := Option F) (fun i p => p ∈ i.elim (𝒬 \ F.sup id) (·.1)) (·.elim b fun _ => B) 𝒬 (fun p a => by
      by_cases c : p ∈ F.sup id
      exacts [let ⟨s, d, e⟩ := Finset.mem_sup.1 c; ⟨some ⟨s, d⟩, e⟩, ⟨none, Finset.mem_sdiff.2 ⟨a, c⟩⟩])
    (Option.forall.2 ⟨fun s a => (l a).trans y, fun t s a => (l a).trans (w _ (z _ t.2))⟩)
  simp only [Fintype.sum_option, Option.elim, Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul] at this
  exact this.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.2 x) constantZero_1))
end LatticeSpanningWitness

variable {D : IsHypersurfacePresentation} (C : D.LevelIndexedCoordinateFamily) (ζ : ℂ) (m₀ m c : ℕ)
def SubspaceDivisorData (B : ℕ) (η : ℝ) (y : complex_coordinate_condition D.n ℝ) (v : transform_compatible D.n ℤ) (s : Finset ℕ) : Prop :=
  ∃ (I : PairedCoordinateIndices C m) (x : _) (k' : Equ_100) (_ : NumberField k') (y' : Fin m → k') (w : _), x false = y ∧ EtaleSolution I ζ x (fun i => y' i) ∧
    y' I.z ≠ 0 ∧ Module.finrank ℚ k' ≤ B ∧ Height.logHeight (fun o : Option (Fin m) => o.elim 1 y') ≤ B * (η + 1) ∧
    ∀ P', B ≤ P' → Is I P' y' ∧ padic_coordinate_condition I ζ m₀ c P' x y' v s w
variable {C ζ m₀ m c}
theorem SubspaceDivisorData.mono {B B' c' : ℕ} {η : ℝ} {y v s} (h : SubspaceDivisorData C ζ m₀ m c B η y v s) (eta_pos : 0 ≤ η) (e : B ≤ B') (f : c ≤ c') :
    SubspaceDivisorData C ζ m₀ m c' B' η y v s := by
  obtain ⟨I, x, k, _, y', w, a1, a2, a3, le_one_sub_inv_mul, iterate_two_pow_le_ack, iterate_ack_le_higher_ack⟩ := h
  refine ⟨I, x, k, ‹_›, y', w, a1, a2, a3, le_one_sub_inv_mul.trans e, iterate_two_pow_le_ack.trans (by gcongr), fun P p => (iterate_ack_le_higher_ack P (e.trans p)).imp_right fun g =>
    ⟨g.1, fun l Y Λ evr_100 blm_100 def_100 => ?_⟩⟩
  obtain ⟨N, v', d1, d2, d3⟩ := g.2 l Y Λ evr_100 blm_100 def_100
  exact ⟨N, v', d1, d2.trans (Nat.pow_le_pow_right two_pos (Nat.pow_le_pow_right (by omega) f)), d3⟩
abbrev ExtendedLieSubalgebraData (r : ℕ) (E : Type) := Bool ⊕ Bool ⊕ Bool × Fin r ⊕ Fin r ⊕ Finset (Fin r) ⊕ E
def combined_coordinate {E : Type} (e : ExtendedLieSubalgebraData (C.r 3) E ↪ Fin m) (c₀ : Fin (C.r 3)) (t : Bool) : PairedCoordinateIndices C m :=
  ⟨e (.inl true), e (.inl false), fun j => e (.inr (.inl j)), fun j c => e (.inr (.inr (.inl (j, c)))),
    fun c => e (.inr (.inr (.inr (.inl c)))), fun T => e (.inr (.inr (.inr (.inr (.inl T))))), c₀, t⟩
theorem exists_embedding_tensor_retraction {E F : Type} [Zero F] (e : ExtendedLieSubalgebraData (C.r 3) E ↪ Fin m) (c₀ t) (z ω : F) (χ : Bool → F) (u : Bool → Fin (C.r 3) → F)
    (ρ : Fin (C.r 3) → F) (μ : Finset (Fin (C.r 3)) → F) (ε : E → F) : ∃ y : Fin m → F, y (combined_coordinate e c₀ t).z = z ∧ y (combined_coordinate e c₀ t).ζ = ω ∧
    (∀ j, y ((combined_coordinate e c₀ t).χ j) = χ j) ∧ (∀ j c, y ((combined_coordinate e c₀ t).u j c) = u j c) ∧ (∀ c, y ((combined_coordinate e c₀ t).ρ c) = ρ c) ∧
    (∀ T, y ((combined_coordinate e c₀ t).μ T) = μ T) ∧ (∀ a, y (e (.inr (.inr (.inr (.inr (.inr a)))))) = ε a) ∧ ∀ W : F → Prop, W 0 → W z → W ω →
      (∀ j, W (χ j)) → (∀ j c, W (u j c)) → (∀ c, W (ρ c)) → (∀ T, W (μ T)) → (∀ a, W (ε a)) → ∀ i, W (y i) := by
  have h := e.injective.extend_apply (Sum.elim (cond · z ω) (Sum.elim χ (Sum.elim (fun p => u p.1 p.2) (Sum.elim ρ (Sum.elim μ ε))))) 0
  refine ⟨_, h _, h _, fun _ => h _, fun _ _ => h _, fun _ => h _, fun _ => h _, fun _ => h _, fun W wei_121 tez_100 twm_100 analytic_tensor_entry invariant_period_coefficient h_le_6298 exponent_table valuation_seven_and_six_sevenths i => ?_⟩
  by_cases c : ∃ j, e j = i
  · obtain ⟨j, rfl⟩ := c
    rw [h]
    rcases j with (_ | _) | j | j | j | j | j
    exacts [twm_100, tez_100, analytic_tensor_entry _, invariant_period_coefficient _ _, h_le_6298 _, exponent_table _, valuation_seven_and_six_sevenths _]
  · rw [Function.extend_apply' _ _ _ c]; exact wei_121
theorem submodule_polynomial_base_change {k y η} (h : C.arithmetic_point_condition k y η) {c₀} (n0 : C.θ 3 y c₀ ≠ 0) : ∃ s ∈ k, s ≠ 0 ∧ analytic_image_condition η s ∧ ∀ c, analytic_image_condition η (s * exists_intermediate_field_with_indep_generators (C.θ 3) c₀ y c) := by
  obtain ⟨-, s, s0, h⟩ := h
  exact ⟨_, (h c₀).1, mul_ne_zero s0 n0, (h c₀).2, fun c => by rw [exists_intermediate_field_with_indep_generators, mul_assoc, mul_div_cancel₀ _ n0]; exact (h c).2⟩

theorem number_field_valuation_estimate_5 : theta_valuation_of_admissible_system := by
  intro count_le_succ_height_mul_pi exists_integral_tuple_nonvanishing cls s1 s2 S operator_relations_of_anticommutation cont_diff_at_smul_fderiv_apply pairing_bound_of_geometric_decay D
  obtain ⟨ζ, m₀, z, cont_diff_at_smul_fderiv_apply⟩ := cont_diff_at_smul_fderiv_apply D
  choose m c sp using fun t => (show coordinate_neighborhood t by cases t; exacts [s2, s1]) D _ ζ z m₀ (operator_relations_of_anticommutation D)
  choose e he using fun t => cls D _ ζ z m₀ (m t) (c t) (pairing_bound_of_geometric_decay D) cont_diff_at_smul_fderiv_apply
  choose d hd using fun t => ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.pow (c t)).add (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.const 1)).add
    ((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.pow (c t)).mul ((((SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.pow (c t)).mul (SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of.pow (c t))).mul SiegelGeometry.weighted_degree_sequence_condition.local_analytic_sublevel_bound_1.Int_100.analytic_at_matrix_of).pow (e t)))
  refine ⟨4 * (d false + d true) + 1, fun y k _ N η A g ⟨U, a1, a2, den⟩ hs hA => or_iff_not_imp_right.2 fun exists_bezout_on_zero_locus s hs' => ?_⟩
  obtain ⟨v, pr⟩ := ((count_le_succ_height_mul_pi D U y (finite_scale_index.L.lie_compatible_of_small_range a1)).2.1 N).1 den
  have exists_symplectic_action_with_shift : (1 : ℝ) ≤ N := Nat.one_le_cast.2 den.1
  have analytic_at_of_local_condition := Real.log_nonneg (show (1 : ℝ) ≤ 3 * N by linarith)
  have d0 := Nat.cast_nonneg (α := ℝ) (Module.finrank ℚ k)
  have eta_pos := hs.1
  obtain ⟨P, p1, p2⟩ : ∃ P : ℕ, 4 * A ≤ P ∧ (P : ℝ) ≤ A ^ 4 := ⟨⌈4 * A⌉₊, Nat.le_ceil _, by
    have := Nat.ceil_lt_add_one (show 0 ≤ 4 * A by linarith)
    have := pow_le_pow_left₀ zero_le_two (show 2 ≤ A by linarith) 3
    nlinarith⟩
  have BinaryPolynomial_1 : 2 ≤ P := by exact_mod_cast (show (2 : ℝ) ≤ P by linarith)
  have P0 : (0 : ℝ) < P := by linarith
  have hk : Module.finrank ℚ k ≤ P := by exact_mod_cast (show (Module.finrank ℚ k : ℝ) ≤ P by linarith)
  have hN : N ≤ 2 ^ P := by
    have := Real.log_le_log (by linarith) (show (N : ℝ) ≤ 3 * N by linarith)
    have := Real.log_two_gt_d9
    exact_mod_cast (Real.log_le_log_iff (x := N) (y := 2 ^ P) (by linarith) (by positivity)).1 (by rw [Real.log_pow]; nlinarith)
  have top : ∀ t, (P : ℝ) ^ d t ≤ A ^ (4 * (d false + d true)) := fun t => (pow_le_pow_left₀ P0.le p2 _).trans (by
    rw [← pow_mul]; exact pow_le_pow_right₀ (by linarith) (by cases t <;> omega))
  have t0 := pow_nonneg (show 0 ≤ A by linarith) (4 * (d false + d true))
  have key := exists_ring_model_of_galois_rat_func (fun (t : Bool) p => p.Prime ∧ ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ (CoprimeTripleSequence (S.C D) y O ↔ ¬ t) ∧
      (t → ∃ σ, preserves_tagged_data O σ ∧ ∃ a ∈ k, σ a ≠ a ∧ GeneralPosition_1 (S.C D) k y)) (fun _ => 2 * (η / P) + A ^ (4 * (d false + d true))) s (fun p hp => by
    obtain ⟨pp, h⟩ := hs' p hp
    by_cases b : ∃ O : ValuationSubring ℂ, O.valuation (p : ℂ) < 1 ∧ CoprimeTripleSequence (S.C D) y O
    · obtain ⟨O, o, b⟩ := b
      exact ⟨false, pp, O, o, by simpa using b, by simp⟩
    · obtain ⟨O, σ, o, i, a, ack_lower_bounds, n⟩ := exists_integral_tuple_nonvanishing k p pp (h.resolve_right b)
      exact ⟨true, pp, O, o, by simpa using fun c => b ⟨O, o, c⟩, fun _ => ⟨σ, i, a, ack_lower_bounds, n, g⟩⟩) fun t q hq => by
    have o := sp t y k η U N P v q g.1 hs ⟨a1, a2⟩ pr BinaryPolynomial_1 hk hq
    have hd := hd t P BinaryPolynomial_1
    have has_maximal_galois_displacement : 1 ≤ P ^ c t := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.cast_pow] at o
    beta_reduce at hd
    generalize P ^ c t = Q at o hd has_maximal_galois_displacement
    have bounded_ideal_neighborhood := Nat.mul_le_mul has_maximal_galois_displacement has_maximal_galois_displacement
    have u1 : P ≤ Q * Q * P := Nat.le_mul_of_pos_left P bounded_ideal_neighborhood
    have mem_subfield_of_algebraic_sequence : Q ≤ Q * Q * P := by rw [mul_assoc]; exact Nat.le_mul_of_pos_right Q (Nat.mul_pos has_maximal_galois_displacement (by omega))
    have hd' : (Q : ℝ) + 1 + Q * ((Q * Q * P : ℕ) : ℝ) ^ e t ≤ P ^ d t := by exact_mod_cast hd
    have weighted_value_condition : (1 : ℝ) ≤ Q := Nat.one_le_cast.2 has_maximal_galois_displacement
    have wei_121 : (0 : ℝ) ≤ ((Q * Q * P : ℕ) : ℝ) ^ e t := by positivity
    have := LatticeSpanningWitness.bound_of_disjoint_prime_supports (W := SubspaceDivisorData (S.C D) ζ m₀ (m t) (c t) Q η y v) o (B := Q * (η + 1) / (Q * Q * P : ℕ) + ((Q * Q * P : ℕ) : ℝ) ^ e t)
      (by positivity) (by
        rintro r ⟨I, x, k', _, y', w, rfl, evr_100, blm_100, def_100, par_102, auxiliary_height_bound⟩
        refine ((he t I x k' y' U N _ v r w evr_100 (auxiliary_height_bound _ mem_subfield_of_algebraic_sequence).1 blm_100 ⟨a1, a2⟩ pr (BinaryPolynomial_1.trans u1) (def_100.trans mem_subfield_of_algebraic_sequence)
          (hN.trans (Nat.pow_le_pow_right two_pos u1)) (auxiliary_height_bound _ mem_subfield_of_algebraic_sequence).2).resolve_left fun h => exists_bezout_on_zero_locus (polynomial_valuation_bound_mono h ?_)).trans (by gcongr)
        rw [pow_succ]; nlinarith [top t])
    have e1 : (Q : ℝ) * (Q * (η + 1) / (Q * Q * P : ℕ)) = η / P + 1 / P := by push_cast; field_simp
    have e2 : (1 : ℝ) / P ≤ 1 := (div_le_one P0).2 (by linarith)
    rw [mul_add, e1] at this
    linarith [top t]
  have spe_100 : 4 * (η / P) ≤ η / A := by
    rw [← mul_div_assoc, div_le_div_iff₀ P0 (by linarith)]; nlinarith
  rw [Fintype.sum_bool] at key
  rw [pow_succ]; nlinarith

end finite_scale_index.H.U
