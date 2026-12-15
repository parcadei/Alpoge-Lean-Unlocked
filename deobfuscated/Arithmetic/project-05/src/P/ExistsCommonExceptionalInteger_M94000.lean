module

public import P.ExistsFiniteFiberOffExceptionalSet_M81284

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
open MetricCone Had_100
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {j : ℕ}

theorem two_le_prime_pow_succ (p j : ℕ) [Fact p.Prime] : 2 ≤ p ^ (j + 1) :=
  Nat.one_lt_pow j.succ_ne_zero (Fact.out : p.Prime).one_lt
private theorem digit_nat_cast (n : ℕ) : admissible_ray_of_local_bounds p 0 (n : ZMod (p ^ (j + 1))) = n := by
  rw [admissible_ray_of_local_bounds, pow_zero, Nat.div_one, ZMod.val_natCast, ZMod.natCast_eq_natCast_iff]
  exact (Nat.mod_modEq _ _).of_dvd (dvd_pow_self p j.succ_ne_zero)
theorem reduce_finsupp_mod_prime_add (a b : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime (a + b) = reduce_finsupp_mod_prime a + reduce_finsupp_mod_prime b :=
  Finsupp.ext fun i => residue_digit_zero_add (a i) (b i)
theorem reduce_finsupp_smul_1 (s : ZMod p) (a : weighted_polynomial_submodule_of_lattice_pairs p j) : reduce_finsupp_mod_prime ((s.val : ZMod (p ^ (j + 1))) • a) = s • reduce_finsupp_mod_prime a :=
  Finsupp.ext fun i => (residue_zero_mul _ (a i)).trans (by rw [digit_nat_cast, ZMod.natCast_zmod_val]; rfl)
theorem reduce_lie_equation (i : ℕ) : reduce_finsupp_mod_prime (lie_preservation_equations i : weighted_polynomial_submodule_of_lattice_pairs p j) = Finsupp.single i 1 := by
  rw [reduce_finsupp_mod_prime, Finsupp.mapRange_single, ← Nat.cast_one (R := ZMod (p ^ (j + 1))), digit_nat_cast, Nat.cast_one]
theorem linear_independent_reduced_pair (g : fib_100 p j) : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0), reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)] := by
  obtain ⟨b, -, hb, -⟩ := exists_surjective_reduction_mod_prime (p := p) (n := j)
  have base : LinearIndependent (ZMod p) ![(Finsupp.single 0 1 : finite_coordinate_space p), Finsupp.single 1 1] :=
    LinearIndependent.pair_iff.2 fun s t e => ⟨by simpa using congrArg (· 0) e, by simpa using congrArg (· 1) e⟩
  have := base.map' (b g).1.toLinearMap (LinearEquiv.ker _)
  convert this using 1
  ext1 i
  fin_cases i <;> simp [← hb, reduce_lie_equation]

def exists_conjugate_correspondence : OnePoint (ZMod p) → OnePoint (ZMod p)
  | OnePoint.infty => (0 : ZMod p)
  | (_ : ZMod p) => OnePoint.infty
theorem ne_conjugate_correspondence (s : OnePoint (ZMod p)) : s ≠ exists_conjugate_correspondence s := by
  induction s using OnePoint.rec
  exacts [OnePoint.infty_ne_coe _, OnePoint.coe_ne_infty _]
theorem projective_conjugate_pair_compatible {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    LinearIndependent (ZMod p) ![projective_linear_combination_1 p d d' s, projective_linear_combination_1 p d d' (exists_conjugate_correspondence s)] := by
  induction s using OnePoint.rec with
  | infty => exact LinearIndependent.pair_symm_iff.1 (by simpa [projective_linear_combination_1, exists_conjugate_correspondence] using h)
  | coe s => exact (LinearIndependent.pair_add_smul_left_iff s).2 h
theorem projective_linear_combination_ne_zero {d d' : finite_coordinate_space p} (h : LinearIndependent (ZMod p) ![d, d']) (s : OnePoint (ZMod p)) :
    projective_linear_combination_1 p d d' s ≠ 0 := (projective_conjugate_pair_compatible h s).ne_zero 0

structure FiberLineRelation (g g' : fib_100 p j) (s : OnePoint (ZMod p)) : Prop where
  line : even_coordinate_form (exists_fraction_of_adjoin_eq g' 0) = projective_linear_combination (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s
  even_form_second_eq : even_coordinate_form (exists_fraction_of_adjoin_eq g' 1) = projective_cases (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) s
  reduce_first_eq : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' 0) = projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) s
  reduce_second_eq : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g' 1) = projective_linear_combination_1 p (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0)) (reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1)) (exists_conjugate_correspondence s)
  span : Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g' '' ({0, 1} : Finset ℕ)) =
    Submodule.span (ZMod (p ^ (j + 1))) (exists_fraction_of_adjoin_eq g '' ({0, 1} : Finset ℕ))
private theorem exists_chart_action_with_prescribed_pair {a b : weighted_polynomial_submodule_of_lattice_pairs p j} (h : LinearIndependent (ZMod p) ![reduce_finsupp_mod_prime a, reduce_finsupp_mod_prime b]) :
    ∃ g : fib_100 p j, exists_fraction_of_adjoin_eq g 0 = a ∧ exists_fraction_of_adjoin_eq g 1 = b := by
  obtain ⟨g, hg⟩ := linear_independent_of_local_matrix ![a, b] (by convert h using 1; ext1 i; fin_cases i <;> rfl) Fin.valEmbedding
  exact ⟨g, hg 0, hg 1⟩
theorem comparison_generators_eq (g : fib_100 p j) (s : OnePoint (ZMod p)) : ∃ g', FiberLineRelation g g' s := by
  have h := linear_independent_reduced_pair g
  induction s using OnePoint.rec with
  | infty =>
    obtain ⟨g', e₀, e₁⟩ := exists_chart_action_with_prescribed_pair (a := exists_fraction_of_adjoin_eq g 1) (b := exists_fraction_of_adjoin_eq g 0) (LinearIndependent.pair_symm_iff.1 h)
    refine ⟨g', congrArg even_coordinate_form e₀, congrArg even_coordinate_form e₁, congrArg reduce_finsupp_mod_prime e₀, by simp [e₁, projective_linear_combination_1, exists_conjugate_correspondence], ?_⟩
    simp only [Finset.coe_pair, Set.image_pair, e₀, e₁, Set.pair_comm]
  | coe s =>
    have disjoint_average_norm_dist_bounds : reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0 + (s.val : ZMod (p ^ (j + 1))) • exists_fraction_of_adjoin_eq g 1) = reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 0) + s • reduce_finsupp_mod_prime (exists_fraction_of_adjoin_eq g 1) := by
      rw [reduce_finsupp_mod_prime_add, reduce_finsupp_smul_1]
    obtain ⟨g', e₀, e₁⟩ := exists_chart_action_with_prescribed_pair (disjoint_average_norm_dist_bounds ▸ (LinearIndependent.pair_add_smul_left_iff s).2 h)
    refine ⟨g', ?_, congrArg even_coordinate_form e₁, (congrArg reduce_finsupp_mod_prime e₀).trans disjoint_average_norm_dist_bounds, congrArg reduce_finsupp_mod_prime e₁, ?_⟩
    · rw [e₀, even_coordinate_form, form_add_period, gram_form_smul]
      rfl
    · simp only [Finset.coe_pair, Set.image_pair, e₀, e₁]
      refine Submodule.ext fun x => ?_
      simp only [Submodule.mem_span_pair]
      exact ⟨fun ⟨a, b, e⟩ => ⟨a, b + a * s.val, by rw [← e]; module⟩,
        fun ⟨a, b, e⟩ => ⟨a, b - a * s.val, by rw [← e]; module⟩⟩

omit [Fact p.Prime] in
theorem is_algebraic_of_polynomial_relation (i : ℕ) : even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) i) = exists_geometric_bound_of_generators (p ^ (j + 1)) (even_embedding i) := gram_single_eq even_embedding i
theorem uniformization_even_coordinate_pair (g : fib_100 p j) : siegel_uniformization_1 (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq g 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) :=
  (uniformization_even_coordinates g Fin.valEmbedding).comp (uniform_fibers_of_equiv (piFinTwoEquiv fun _ => ZMod (p ^ (j + 1))))
theorem siegel_uniformization_even (g : fib_100 p j) (i : ℕ) : siegel_uniformization_1 (even_coordinate_form (exists_fraction_of_adjoin_eq g i)) :=
  (joint_iff_marginals_and_independence.1 (uniformization_even_coordinates g (⟨fun _ : Unit => i, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
private theorem siegel_uniformization_1.residue_compatible_of_uniformization {Γ : Type} [Fintype Γ] {E E' : characteristic_locus → Γ} (h : siegel_uniformization_1 E) (h' : siegel_uniformization_1 E') : residue_families_compatible E E' :=
  fun c => (h.2 c).trans (h'.2 c).symm
theorem exists_disjoint_reindexing {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) :
    ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ E₁ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) ∧ prime_power_lift_condition_reindex σ E₂ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1) := by
  obtain ⟨σ, e⟩ := conj' hE.1 (uniformization_even_coordinate_pair 1).1 (siegel_uniformization_1.residue_compatible_of_uniformization hE (uniformization_even_coordinate_pair 1))
  exact ⟨σ, congrArg (Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ ·) e⟩
private theorem exists_residue_reindexing_1 {Δ : Type} {Z : characteristic_locus → Δ} (int_109 : Loc Z) : ∃ σ : residue_coordinate_space, characteristic_label_condition p j (prime_power_lift_condition_reindex σ Z) := by
  obtain ⟨I, hI⟩ := int_109
  let Γ := (n : I) → Fin (SizedAtLeastTwo.size (n : prime_measure_index))
  let N := Fintype.card (Γ × Fin (p ^ (j + 1) + 1))
  have hN : p ^ (j + 1) + 1 ≤ N := by
    simp only [N, Fintype.card_prod, Fintype.card_fin]
    exact Nat.le_mul_of_pos_left _ Fintype.card_pos
  have hq := two_le_prime_pow_succ p j
  have : NeZero N := ⟨by omega⟩
  let e : ZMod N ≃ Γ × Fin (p ^ (j + 1) + 1) := Fintype.equivOfCardEq (ZMod.card N)
  have u : siegel_uniformization_1 (exists_geometric_bound_of_generators N 0) :=
    (joint_iff_marginals_and_independence.1 (uniformization_row_sum (q := N) (by omega) (⟨fun _ : Unit => 0, fun _ _ _ => rfl⟩ : Unit ↪ ℕ))).1 ()
  have u' : siegel_uniformization_1 (Prod.fst ∘ e ∘ exists_geometric_bound_of_generators N 0) :=
    (uniform_pair_iff.1 (show siegel_uniformization_1 (exi_114 _ (Prod.snd ∘ e ∘ exists_geometric_bound_of_generators N 0)) from u.comp (uniform_fibers_of_equiv e))).1
  obtain ⟨σ, hσ⟩ := conj' (finite_projection_uniformization I).1 u'.1 (siegel_uniformization_1.residue_compatible_of_uniformization (finite_projection_uniformization I) u')
  refine ⟨σ, {sum_sq_norm_inner_matrix_mul_vec_eq N 0}, fun ω ω' h => hI fun n hn => ?_, fun l hl => ?_⟩
  · have c : exists_geometric_bound_of_generators N 0 ω = exists_geometric_bound_of_generators N 0 ω' := by rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, h _ (by simp)]
    have : prime_power_lift_condition_reindex σ (fin_110 I) ω = prime_power_lift_condition_reindex σ (fin_110 I) ω' := by simp only [hσ, Function.comp, c]
    exact congrFun this ⟨n, hn⟩
  · have := congrArg Prod.fst (Finset.mem_singleton.1 hl)
    simp only [sum_sq_norm_inner_matrix_mul_vec_eq] at this
    omega
theorem exists_residue_reindexing {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))} (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) {Δ : Type} {Z : characteristic_locus → Δ}
    (int_109 : Indep (exi_114 E₁ E₂) Z) : ∃ σ : residue_coordinate_space, prime_power_lift_condition_reindex σ E₁ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0) ∧
      prime_power_lift_condition_reindex σ E₂ = even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1) ∧ characteristic_label_condition p j (prime_power_lift_condition_reindex σ Z) := by
  obtain ⟨τ, I, hI, off⟩ := exists_residue_reindexing_1 (p := p) (j := j) int_109.2.1
  have u := uniformization_even_coordinate_pair (1 : fib_100 p j)
  have dep : DependsOn (exi_114 (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 0)) (even_coordinate_form (exists_fraction_of_adjoin_eq (1 : fib_100 p j) 1)))
      (({sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding 0), sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding 1)} : Finset prime_measure_index) : Set prime_measure_index) := fun ω ω' h => by
    simp only [is_algebraic_of_polynomial_relation, exi_114, exists_geometric_bound_of_generators]
    rw [h _ (by simp), h _ (by simp)]
  have ind := indep_of_disjoint_supports dep hI (by simp [off])
  obtain ⟨σ, e⟩ := conj' (hE.1.exi_114 int_109.2.1) (u.1.exi_114 ind.2.1) fun c => by
    have law : thi_100 (fun ω => prime_power_lift_condition_reindex τ Z ω = c.2) = thi_100 fun ω => Z ω = c.2 := frame_matrix_reindex_eq τ (int_109.2.1.comp (· = c.2))
    simp only [Prod.ext_iff (y := c)]
    rw [int_109.2.2, ind.2.2, law, siegel_uniformization_1.residue_compatible_of_uniformization hE u]
  have eZ : prime_power_lift_condition_reindex σ Z = prime_power_lift_condition_reindex τ Z := congrArg (Prod.snd ∘ ·) e
  exact ⟨σ, congrArg (Prod.fst ∘ Prod.fst ∘ ·) e, congrArg (Prod.snd ∘ Prod.fst ∘ ·) e, I, eZ ▸ hI, off⟩
theorem local_integrality_smul (σ : residue_coordinate_space) (x : W.M.F) : isi_100 (σ • x) = isi_100 x := by rw [isi_100, isi_100, ← dist_smul σ x, pri_109]
theorem pair_sum_reindex {q y : ReductionCompatible W (j + 1)} (hq : Eqv q) (hy : Eqv y) {E₁ E₂ : characteristic_locus → ZMod (p ^ (j + 1))}
    (hE : siegel_uniformization_1 (exi_114 E₁ E₂)) (σ : residue_coordinate_space) (s) : σ • scaled_pair_sum q y E₁ E₂ s = scaled_pair_sum q y (prime_power_lift_condition_reindex σ E₁) (prime_power_lift_condition_reindex σ E₂) s := by
  obtain ⟨u, u', -⟩ := uniform_pair_iff.1 (uniformization_projective_transform hE s).1
  rw [scaled_pair_sum, smul_box_add, hq σ _ u, hy σ _ u']
  induction s using OnePoint.rec <;> rfl

variable [W.IsDense]
theorem uniform_criterion_even_embedding {x : ReductionCompatible W (j + 1)} (hx : Eqv x) (g : fib_100 p j) : (fiber_nilpotent_generators_1 even_embedding g 0).uniform_polynomial_criterion W (x (even_coordinate_form (exists_fraction_of_adjoin_eq g 1))) := by
  have u := (uniform_pair_iff.1 (uniformization_even_coordinate_pair (1 : fib_100 p j))).2.1
  have e : x (even_coordinate_form (exists_fraction_of_adjoin_eq g 1)) = lie_representation_of_adjoint_generation _ even_embedding g • x (even_coordinate_form (exists_fraction_of_adjoin_eq 1 1)) := by
    rw [hx _ _ u, residue_coordinate_equivariance even_embedding (two_le_prime_pow_succ p j)]
    rfl
  rw [e, FilteredNilpotentGenerators.uniform_polynomial_criterion, fiber_nilpotent_generators_1, inv_smul_smul]
  refine ((hx.exists_base_coordinates_of_galois_stable_line u).supported_on_of_depends_on (I := {sum_sq_norm_inner_matrix_mul_vec_eq (p ^ (j + 1)) (even_embedding 1)}) fun ω ω' h => ?_).exists_common_exceptional_integer
    (Finset.disjoint_singleton.2 fun e => zero_ne_one (even_embedding.injective (congrArg Prod.snd e)))
  rw [is_algebraic_of_polynomial_relation, exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, h _ (by simp)]
theorem prime_level_condition_1.exists_common_exceptional_integer {y : W.M.F} (hy : prime_level_condition_1 p j y) (i : ℕ) : (fiber_nilpotent_generators_1 even_embedding (1 : fib_100 p j) i).uniform_polynomial_criterion W y := by
  obtain ⟨I, hI, off⟩ := hy
  rw [FilteredNilpotentGenerators.uniform_polynomial_criterion, fiber_nilpotent_generators_1, map_one, inv_one, one_smul]
  exact hI.exists_common_exceptional_integer (by simp [off])

end Ari_102.PrimeLocalAnalysis.IntegrablePrimeWeights
