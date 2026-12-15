import P.OrderedFamilyIso_M48252
import P.HomogeneousRelationOfGradedVanishing_M28702

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.IntegralExtensions.M
open Matrix finite_scale_index.fib_100 finite_scale_index.Z.Ari_100 PadicInt
open SiegelGeometry (HomogeneousEliminationData)
open SiegelGeometry.F (exists_intermediate_field_with_indep_generators)
variable {p n j : ℕ} [hp : Fact p.Prime] {D : IsHypersurfacePresentation} {C : D.LevelIndexedCoordinateFamily} {σ τ : InvariantTensorStabilizer} {x x' y y' : complex_coordinate_condition D.n ℝ} {u w : ℕ → transform_compatible D.n ℤ} {M : ℕ}
  {γ : matrix_transformation_group D.n}

def pow_100 (j : ℕ) : transform_compatible n ℤ_[p] →+* transform_compatible n (ZMod (p ^ j)) := (toZModPow j).mapMatrix
def sum_mul_vec_smul (N : ℕ) : transform_compatible n ℤ →+* transform_compatible n (ZMod N) := (Int.castRingHom _).mapMatrix
def residue_factors_through_zmod : transform_compatible n ℤ →+* transform_compatible n ℤ_[p] := (Int.castRingHom _).mapMatrix
lemma integral_matrix_residue_bound (A : transform_compatible n ℤ) : pow_100 j (residue_factors_through_zmod (p := p) A) = sum_mul_vec_smul _ A := Matrix.ext fun _ _ => map_intCast (toZModPow j) _
lemma entry_congruence_iff_reduction_eq {a b : transform_compatible n ℤ_[p]} : (∀ k k', (p : ℤ_[p]) ^ j ∣ a k k' - b k k') ↔ pow_100 j a = pow_100 j b := by
  simp only [← Ideal.mem_span_singleton, ← ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero]
  exact Matrix.ext_iff
lemma matrix_eq_of_mul_vec_eq_2 {a b : transform_compatible n ℤ_[p]} (h : ∀ j, pow_100 j a = pow_100 j b) : a = b := Matrix.ext fun k k' =>
  ext_of_toZModPow.1 fun j => congrFun (congrFun (h j) k) k'
lemma different_bound_eq_of_congruence {i : ℕ} {a b : transform_compatible n ℤ_[p]} (l : i ≤ j) (h : pow_100 j a = pow_100 j b) : pow_100 i a = pow_100 i b :=
  entry_congruence_iff_reduction_eq.1 fun k k' => (pow_dvd_pow _ l).trans (entry_congruence_iff_reduction_eq.2 h k k')
lemma congruent_iff_norm_sub_le {a b : transform_compatible n ℤ_[p]} : pow_100 j a = pow_100 j b ↔ ∀ k k', ‖(a - b) k k'‖ ≤ (p : ℝ) ^ (-j : ℤ) := by
  simp only [← entry_congruence_iff_reduction_eq, norm_le_pow_iff_mem_span_pow, Ideal.mem_span_singleton, Matrix.sub_apply]
lemma exists_level_controlling_entry_distances {ε : ℝ} (e : 0 < ε) : ∃ j, ∀ a b : transform_compatible n ℤ_[p], pow_100 j a = pow_100 j b → ∀ k k', ‖(a - b) k k'‖ < ε :=
  (exists_pow_neg_lt p e).imp fun _ l _ _ h k k' => (congruent_iff_norm_sub_le.1 h k k').trans_lt l
lemma weighted_derivative_sequence : 0 < p ^ j := pow_pos hp.out.pos j
lemma exists_uniform_theta_exponent : 0 < 3 * p ^ j := Nat.mul_pos three_pos weighted_derivative_sequence
variable {a b : transform_compatible D.n ℤ_[p]}
lemma mk_iff : CompatibleLevelCorrespondences C σ y y' a ↔ ∃ w, C.GaloisLevelCompatibility σ y y' w ∧ ∀ j, pow_100 j a = sum_mul_vec_smul _ (w (p ^ j)) :=
  exists_congr fun w => and_congr_right fun _ => forall_congr' fun j => (entry_congruence_iff_reduction_eq (b := residue_factors_through_zmod (w (p ^ j)))).trans (by rw [integral_matrix_residue_bound])
omit hp in
lemma cyclotomic_exponents_compatible (m : C.GaloisLevelCompatibility σ y y' u) {N : ℕ} (M0 : 0 < M) (d : N ∣ M) : ConjugatePeriodLattice N (u N) (u M) := (C.wf _ _ _ _ m).2.2.2.1 N M M0 d
omit hp in
lemma lift_unique_of_jacobian (m : C.GaloisLevelCompatibility σ y y' u) (m' : C.GaloisLevelCompatibility σ y y' w) {N : ℕ} (is_compatible_lie_extension : 0 < N) : ConjugatePeriodLattice N (w N) (u N) := by
  obtain ⟨β, b, e, c⟩ := (graded_matrix_ring C).aeval_preserves_congruence m (one_mem _) ((analytic_on_complex_ball.P.one_matrix_action y).symm ▸ m' :)
  obtain rfl : β = 1 := congrArg Subtype.val (analytic_on_complex_ball.P.exists_embedding_transcendental_image L.canonical_heights dvd_rfl (C.wf _ _ _ _ m).2.1 ⟨β, b⟩ e.symm)
  simpa using c N is_compatible_lie_extension
lemma exists_compatible_padic_lift (m : C.GaloisLevelCompatibility σ y y' w) : ∃ a : transform_compatible D.n ℤ_[p], ∀ j, pow_100 j a = sum_mul_vec_smul _ (w (p ^ j)) := by
  have h : ∀ k k' i, (p : ℤ) ^ i ∣ w (p ^ (i + 1)) k k' - w (p ^ i) k k' := fun k k' i => by
    exact_mod_cast is_symm_congr (cyclotomic_exponents_compatible m weighted_derivative_sequence (pow_dvd_pow p i.le_succ)) k k'
  exact ⟨fun k k' => ofIntSeq _ (isCauSeq_padicNorm_of_pow_dvd_sub _ p (h k k')), fun j => Matrix.ext fun k k' =>
    toZModPow_ofIntSeq_of_pow_dvd_sub _ p (h k k') j⟩
lemma level_reduction_eq_of_congruence (h : CompatibleLevelCorrespondences C σ y y' a) (m : C.GaloisLevelCompatibility σ y y' u) (M0 : 0 < M) (d : p ^ j ∣ M) {A : transform_compatible D.n ℤ} (c : ConjugatePeriodLattice M (u M) A) :
    pow_100 j a = sum_mul_vec_smul _ A := by
  obtain ⟨w, m', e⟩ := mk_iff.1 h
  exact (e j).trans (local_conjugacy_of_period_lattice.1 (conjugate_period_lattice_trans (lift_unique_of_jacobian m m' weighted_derivative_sequence) (conjugate_period_lattice_trans (cyclotomic_exponents_compatible m M0 d) (conjugate_period_lattice_of_dvd_1 d c))))
lemma compatible_level_correspondence_unique (h : CompatibleLevelCorrespondences C σ y y' a) (h' : CompatibleLevelCorrespondences C σ y y' b) : a = b := h.elim fun _ m => matrix_eq_of_mul_vec_eq_2 fun _ =>
  (level_reduction_eq_of_congruence h m.1 weighted_derivative_sequence dvd_rfl conjugate_period_lattice_refl).trans (level_reduction_eq_of_congruence h' m.1 weighted_derivative_sequence dvd_rfl conjugate_period_lattice_refl).symm
lemma compatible_correspondences_mul (h : CompatibleLevelCorrespondences C σ x y a) (h' : CompatibleLevelCorrespondences C τ y y' b) : CompatibleLevelCorrespondences C (τ * σ) x y' (b * a) := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', e'⟩ := mk_iff.1 h'
  exact mk_iff.2 ⟨_, C.mul _ _ _ _ _ _ _ m m', fun j => by rw [map_mul, map_mul, e, e']⟩
lemma mk_one (m : y ∈ D.X) (g : γ ∈ D.norm_kronecker_eq_mul 3) : CompatibleLevelCorrespondences C 1 y (arithmeticAction_1 γ y) (residue_factors_through_zmod (p := p) γ.1) :=
  mk_iff.2 ⟨_, (graded_matrix_ring C).one' m g, fun _ => integral_matrix_residue_bound _⟩
lemma exists_inverse_conjugate_lattice (h : CompatibleLevelCorrespondences C σ y y' a) : ∃ b, CompatibleLevelCorrespondences C σ⁻¹ y' y b ∧ b * a = 1 := by
  obtain ⟨w, m, e⟩ := mk_iff.1 h
  obtain ⟨w', m', c⟩ := C.inv _ _ _ _ m
  obtain ⟨b, e'⟩ := exists_compatible_padic_lift (p := p) m'
  exact ⟨b, mk_iff.2 ⟨_, m', e'⟩, matrix_eq_of_mul_vec_eq_2 fun j => by
    rw [map_mul, e, e', ← map_mul, map_one, ← map_one (sum_mul_vec_smul (p ^ j))]; exact local_conjugacy_of_period_lattice.1 (c _ weighted_derivative_sequence)⟩
lemma adjoin_root_mem_change_basis (h : CompatibleLevelCorrespondences C σ y y' a) : y ∈ D.X ∧ y' ∈ D.X := h.elim fun _ m => ⟨(C.wf _ _ _ _ m.1).1, (C.wf _ _ _ _ m.1).2.1⟩
lemma residue_intertwines (g : γ ∈ D.norm_kronecker_eq_mul 3) (h : CompatibleLevelCorrespondences C σ y y a) (h' : CompatibleLevelCorrespondences C σ (arithmeticAction_1 γ y) (arithmeticAction_1 γ y) b) : b * residue_factors_through_zmod γ.1 = residue_factors_through_zmod γ.1 * a :=
  compatible_level_correspondence_unique (σ := σ) (compatible_correspondences_mul (mk_one (adjoin_root_mem_change_basis h).1 g) h' :) (compatible_correspondences_mul h (mk_one (adjoin_root_mem_change_basis h).1 g) :)
lemma level_correspondence_conjugate (g : γ ∈ D.norm_kronecker_eq_mul 3) (h : CompatibleLevelCorrespondences C σ y y a) : CompatibleLevelCorrespondences C σ (arithmeticAction_1 γ y) (arithmeticAction_1 γ y) (residue_factors_through_zmod γ.1 * (a * residue_factors_through_zmod γ⁻¹.1)) := by
  have := mk_one (C := C) (p := p) (rescaled_vector_mem g (adjoin_root_mem_change_basis h).1) (inv_mem g)
  rw [inverse_action_action] at this
  exact (compatible_correspondences_mul (compatible_correspondences_mul this h) (mk_one (adjoin_root_mem_change_basis h).1 g) :)
omit hp in
lemma map_matrix_ad {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (x : complex_coordinate_condition D.n R) :
    f.mapMatrix (ad D.L R x) = ad D.L R' (f ∘ x) := by
  ext i k; simp [ad, Matrix.sum_apply]
omit hp in
lemma map_matrix_mul_vec_1 {R R' : Type} [CommRing R] [CommRing R'] (f : R →+* R') (g : transform_compatible n R) (x : complex_coordinate_condition n R) :
    f ∘ (g *ᵥ x) = f.mapMatrix g *ᵥ (f ∘ x) := funext fun i => RingHom.map_mulVec f g x i
lemma product_field_automorphism_of_compatible_levels (h : CompatibleLevelCorrespondences C σ y y' a) : Lie.ProductFieldAutomorphism D.L a := by
  obtain ⟨b, -, e⟩ := exists_inverse_conjugate_lattice h
  obtain ⟨w, m, r⟩ := mk_iff.1 h
  refine ⟨⟨⟨a, b, mul_eq_one_comm.1 e, e⟩, rfl⟩, fun x => matrix_eq_of_mul_vec_eq_2 fun j => ?_⟩
  choose z hz using fun i => ZMod.intCast_surjective (toZModPow j (x i))
  have c : sum_mul_vec_smul _ _ = sum_mul_vec_smul _ _ := local_conjugacy_of_period_lattice.1 ((C.wf _ _ _ _ m).2.2.2.2 _ (weighted_derivative_sequence (p := p) (j := j)) z).1
  rw [map_mul, map_mul, sum_mul_vec_smul, map_matrix_ad, map_matrix_ad, map_matrix_mul_vec_1, ← sum_mul_vec_smul, ← r, show Int.castRingHom _ ∘ z = toZModPow j ∘ x from funext hz] at c
  rw [map_mul, map_mul, pow_100, map_matrix_ad, map_matrix_ad, map_matrix_mul_vec_1]
  exact c
omit hp in
lemma exists_galois_level_witness (M0 : 0 < M) (lie_word_functional_list : 3 ∣ M) (z : σ (C.ζ M) = C.ζ M) (m : x ∈ D.X) {c₀} (n : C.θ M x c₀ ≠ 0)
    (h : ∀ i, σ (exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i) = exists_intermediate_field_with_indep_generators (C.θ M) c₀ x i) : ∃ w, C.GaloisLevelCompatibility σ x x w ∧ ConjugatePeriodLattice M (w M) 1 := by
  obtain ⟨x', u, k, c⟩ := (C.ex M σ M0 lie_word_functional_list z).1 x m
  have q := (C.ex M σ M0 lie_word_functional_list z).2 _ _ _ k c
  obtain ⟨β, g, e⟩ := ((C.base M M0 lie_word_functional_list).1.sep _ q.2.1 _ m).1 (homogeneous_elimination_of_weighted_matrix ((eq_zero_of_all_conjugates_killed q _).2 n) n fun i => (h i).symm.trans (filtered_expansion_entries q _ i))
  have r := ((local_matrix_mul_vec_mem D (graded_matrix_ring C) _ _ _ _ k).2.2.1 β (generated_le_of_subset lie_word_functional_list g)).1
  rw [← e] at r
  exact ⟨_, r, mul_one (1 : transform_compatible D.n ℤ) ▸ conjugate_period_lattice_mul (exists_entry_sub_one_eq_mul g) c⟩
lemma exists_compatible_level_endomorphism {F : Subfield ℂ} (r : cartier_image_condition C F y) (f : ∀ z ∈ F, σ z = z) : ∃ a : transform_compatible D.n ℤ_[p], CompatibleLevelCorrespondences C σ y y a := by
  obtain ⟨c₁, n⟩ := Function.ne_iff.1 ((def_100 C).model.ne y r.1)
  obtain ⟨w, m, -⟩ := exists_galois_level_witness three_pos dvd_rfl (f _ r.2.1) r.1 n fun i => f _ (r.2.2 i c₁)
  exact (exists_compatible_padic_lift m).imp fun a e => mk_iff.2 ⟨w, m, e⟩

omit hp in
theorem rep (norm_kronecker_eq_mul : Z.multivariate_polynomial_condition_14) : mv_polynomial_relation_condition := fun D C p _ => by
  classical
  refine ⟨fun σ y y' w m => (exists_compatible_padic_lift m).imp fun a e => ⟨mk_iff.2 ⟨w, m, e⟩, fun b h => compatible_level_correspondence_unique h (mk_iff.2 ⟨w, m, e⟩)⟩,
    fun _ _ _ _ => product_field_automorphism_of_compatible_levels, fun F y r => ?_⟩
  choose! ρ h using fun σ f => exists_compatible_level_endomorphism (p := p) (σ := σ) r f
  refine ⟨ρ, h, compatible_level_correspondence_unique (h 1 fun _ _ => rfl) (by simpa [analytic_on_complex_ball.P.one_matrix_action] using mk_one (C := C) (p := p) r.1 (one_mem _)),
    fun σ f τ g => compatible_level_correspondence_unique (h _ fun z m => (congrArg σ (g z m)).trans (f z m)) (compatible_correspondences_mul (h τ g) (h σ f)), fun ε e => ?_⟩
  obtain ⟨j, hj⟩ := exists_level_controlling_entry_distances (p := p) (n := D.n) e
  have lie_word_functional_list := dvd_mul_right 3 (p ^ j)
  obtain ⟨c₀, n0⟩ := Function.ne_iff.1 ((C.base _ exists_uniform_theta_exponent lie_word_functional_list).1.model.ne y r.1)
  obtain ⟨c₁, n1⟩ := Function.ne_iff.1 ((def_100 C).model.ne y r.1)
  refine ⟨insert (C.ζ (3 * p ^ j)) (Finset.univ.image (exists_intermediate_field_with_indep_generators (C.θ (3 * p ^ j)) c₀ y)), fun a ha => ?_, fun σ f k => hj _ _ ?_⟩
  · rcases Finset.mem_insert.1 ha with rfl | ha
    · exact (C.base _ exists_uniform_theta_exponent lie_word_functional_list).2.tower_top F
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 ha
    exact ((norm_kronecker_eq_mul D C _ 0 Fin.elim0 c₀ ⟨exists_uniform_theta_exponent, ⟨1, lie_word_functional_list, fun i => i.elim0⟩, fun i => i.elim0⟩ y r.1 n0).2 c₁ (.inl i) n1).ringHom_of_comp_eq
      (RingHom.codRestrict (Subalgebra.val _).toRingHom F fun x => Algebra.adjoin_le (S := { F.toSubring with
        algebraMap_mem' := fun r => SubfieldClass.ratCast_mem F r }) (by rintro _ ⟨i, rfl⟩; exact r.2.2 i c₁) x.2) (RingHom.id _)
      (fun x y c => Subtype.ext (congrArg Subtype.val c :)) rfl
  obtain ⟨w, m, c⟩ := exists_galois_level_witness exists_uniform_theta_exponent lie_word_functional_list (k _ (Finset.mem_insert_self _ _)) r.1 n0 fun i =>
    k _ (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))
  rw [level_reduction_eq_of_congruence (h σ f) m exists_uniform_theta_exponent (dvd_mul_left _ _) c, map_one, map_one]

end finite_scale_index.IntegralExtensions.M
