import P.InvolutionPreservingRepresentation_M48376
import P.FgAdjoinAndIsTranscendenceBasis_M97268
import P.TraceSpanOfPairedScalars_M08935

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PolynomialMatrixIntegrals
open Matrix Finset
open PolynomialMethods (HeightAxioms)
open PolynomialMethods.B (residue_subgroup rational_matrix_bound log_height_monomials_le_1)
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E exists_alg_hom_of_relations)
open scoped Pointwise
def matrix_submodule_condition_3 : Prop := ∀ (a b : Type) [Fintype a] [Fintype b] R (A : Matrix a b ℚ), ContainsSpecialLinear_1 R → Fintype.card a ≤ R → Fintype.card b ≤ R →
  (∀ i j, HeightAxioms R (A i j)) → ∃ G : Matrix b a ℚ, A * G * A = A ∧ ∀ i j, HeightAxioms (E 1 R) (G i j)
def bounded_field_representation {α β : Type} (k Q : ℕ) (x : Matrix α β ℚ) : Prop := ∀ i j, HeightAxioms (E k Q) (x i j)
variable {n k l Q : ℕ} {α β γ : Type} {ψ a : M n ℚ} {U : Submodule ℚ (M n ℚ)} {S : Set (M n ℚ)}
theorem bounded_field_representation.mono {x : Matrix α β ℚ} (h : bounded_field_representation k Q x) (e : k ≤ l := by omega) : bounded_field_representation l Q x := fun i j => log_height_monomials_le_1 (h i j) (PolynomialMatrix_4.exp_bound_mono e Q)
theorem bounded_field_representation.rational_matrix_bound_base {x : Matrix α β ℚ} (h : bounded_field_representation k Q x) : rational_matrix_bound 0 (E k Q) x := fun i j => .measure_singleton_eq_zero (h i j) le_rfl
theorem BoundedProjectionData.analytic_growth_of_local_bounds {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : BoundedProjectionData U b b') (h' : BoundedProjectionData U d d') {N : Type}
    [AddCommGroup N] [Module ℚ N] (β : M n ℚ →ₗ[ℚ] M n ℚ →ₗ[ℚ] N) : ∑ i, β (b i) (b' i) = ∑ j, β (d j) (d' j) := by
  rw [sum_congr rfl fun i _ => congrArg (β · (b' i)) (h'.e _ (h.m i)).symm, sum_congr rfl fun j _ => congrArg (β (d j)) (h.e' _ (h'.m' j)).symm]
  simp only [map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, trace_mul_comm (b _)]
  exact sum_comm
theorem BoundedProjectionData.projection_sum_independent_of_basis {ι κ : Type} [Fintype ι] [Fintype κ] {b b' : ι → M n ℚ} {d d' : κ → M n ℚ} (h : BoundedProjectionData U b b') (h' : BoundedProjectionData U d d') (y : M n ℚ) :
    ∑ i, b i * y * b' i = ∑ j, d j * y * d' j := h.analytic_growth_of_local_bounds h' (LinearMap.mul ℚ _ ∘ₗ LinearMap.mulRight ℚ y)
theorem transfer_local_bound_1 (S : Set (M n ℚ)) : Submodule.span ℚ (insert 1 S ^ (n * n)) = (Algebra.adjoin ℚ S).toSubmodule :=
  le_antisymm (Submodule.span_le.2 (set_pow_induction_1 (P := fun _ x => x ∈ Algebra.adjoin ℚ S) (one_mem _) (fun _ _ _ r p =>
    mul_mem p (r.elim (fun e => e ▸ one_mem _) fun e => Algebra.subset_adjoin e)) _)) (trace_span_of_paired_scalars S (by simp [Module.finrank_matrix]))
variable (g : ContainsSpecialLinear_1 Q)
include g
theorem specializes_of_normalized_monomials {x : Matrix α β ℚ} {j : ℕ} (h : rational_matrix_bound j (E k Q) x) (e : j ≤ 99 := by omega) : bounded_field_representation (k + 1) Q x := fun i j => (h i j).con_101 g e
theorem mul_comp_group_hom [Fintype β] (c : Fintype.card β ≤ Q) {x : Matrix α β ℚ} {y : Matrix β γ ℚ} (u : bounded_field_representation k Q x) (v : bounded_field_representation k Q y) :
    bounded_field_representation (k + 1) Q (x * y) := specializes_of_normalized_monomials g (rational_matrix_bound.mul (g.E k) (exists_alg_hom_of_relations k c) u.rational_matrix_bound_base v.rational_matrix_bound_base)
theorem sum_mul_pow_eq_pow_mul_sum {r : ℕ} (c : r ≤ Q) {f : Fin r → Matrix α β ℚ} (u : ∀ i, bounded_field_representation k Q (f i)) : bounded_field_representation (k + 1) Q (∑ i, f i) :=
  specializes_of_normalized_monomials g (rational_matrix_bound.pol_100 (g.E k) (exists_alg_hom_of_relations k ((Fintype.card_fin r).trans_le c)) fun i => (u i).rational_matrix_bound_base)
theorem bounded_field_representation_one [DecidableEq α] : bounded_field_representation (k + 1) Q (1 : Matrix α α ℚ) := specializes_of_normalized_monomials g (rational_matrix_bound.tendsto_of_flat_valuation_transfer (j := 0))
theorem inv_mem_and_lie_automorphism (lin : matrix_submodule_condition_3) [Fintype α] [Fintype β] (c : Fintype.card α ≤ Q) (d : Fintype.card β ≤ Q) {A : Matrix α β ℚ} (h : bounded_field_representation k Q A) :
    ∃ G : Matrix β α ℚ, A * G * A = A ∧ bounded_field_representation (k + 1) Q G := lin _ _ _ A (g.E k) (exists_alg_hom_of_relations k c) (exists_alg_hom_of_relations k d) h
variable (h_loc_20795 : n * n ≤ Q)
include h_loc_20795
omit g in
theorem common_zero_iff_of_span_eq : Fintype.card (Fin n) ≤ Q := (Fintype.card_fin n).trans_le ((Nat.le_mul_self n).trans h_loc_20795)
theorem local_number_field_estimate {x y : M n ℚ} (u : bounded_field_representation k Q x) (v : bounded_field_representation k Q y) : bounded_field_representation (k + 1) Q (x * y) := mul_comp_group_hom g (common_zero_iff_of_span_eq h_loc_20795) u v
theorem trace_bound_of_entry_bounds {x : M n ℚ} (u : bounded_field_representation k Q x) : HeightAxioms (E (k + 1) Q) x.trace :=
  (residue_subgroup.pol_100 (g.E k) (.measure_singleton_eq_zero (exists_alg_hom_of_relations k (common_zero_iff_of_span_eq h_loc_20795))) fun i => u.rational_matrix_bound_base i i).con_101 g
theorem det_scaled_evaluations_eq_smul (h : ∀ s ∈ S, bounded_field_representation 0 Q s) : ∀ x ∈ insert 1 S ^ (n * n), bounded_field_representation 2 Q x := fun x p i j => log_height_monomials_le_1
  ((set_pow_induction_1 (P := fun j x => rational_matrix_bound (4 * j) Q x) rational_matrix_bound.tendsto_of_flat_valuation_transfer (fun _ _ _ r p => rational_matrix_bound.mul g (common_zero_iff_of_span_eq h_loc_20795) p (r.elim (fun e => e ▸ rational_matrix_bound.tendsto_of_flat_valuation_transfer) fun e =>
    (h _ e).rational_matrix_bound_base.mono (Nat.zero_le _))) _ x p i j).differential_elimination_bound g) ((PolynomialMatrix_4.refinement_mono_left (by omega) Q).trans (PolynomialMatrix_4.iterated_finite_family_bound g h_loc_20795))
variable (lin : matrix_submodule_condition_3)
include lin
theorem exists_bounded_basis_data {T : Set (M n ℚ)} (e : Submodule.span ℚ T = U) (nd : Non_101 U) (h : ∀ x ∈ T, bounded_field_representation k Q x) :
    ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ, BoundedProjectionData U b b' ∧ ∀ i, b i ∈ T ∧ bounded_field_representation (k + 5) Q (b' i) := by
  obtain ⟨r, l, v, m, rfl⟩ : ∃ r ≤ Q, ∃ v : Fin r → M n ℚ, (∀ i, v i ∈ T) ∧ Submodule.span ℚ (Set.range v) = U :=
    (Submodule.exists_fun_fin_finrank_span_eq ℚ T).elim fun v p => ⟨_, (Submodule.finrank_le _).trans
      (by simpa [Module.finrank_matrix] using h_loc_20795), v, p.1, p.2.1.trans e⟩
  obtain ⟨Γ, hΓ⟩ : ∃ Γ : M r ℚ, Γ = of fun i j => (v i * v j).trace := ⟨_, rfl⟩
  have c := (Fintype.card_fin r).trans_le l
  obtain ⟨G, g1, g2⟩ := inv_mem_and_lie_automorphism g lin c c (A := Γ) (k := k + 2) (by subst hΓ; exact fun i j => trace_bound_of_entry_bounds g h_loc_20795 (local_number_field_estimate g h_loc_20795 (h _ (m i)) (h _ (m j))))
  have s : ∀ c : Fin r → ℚ, ∑ i, c i • v i ∈ Submodule.span ℚ (Set.range v) := fun c =>
    sum_mem fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have t : ∀ (c : Fin r → ℚ) j, (v j * ∑ i, c i • v i).trace = (Γ *ᵥ c) j := fun c j => by
    simp only [hΓ, mul_sum, mul_smul_comm, trace_sum, trace_smul, mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (c _)]
  have z : ∀ (G : M r ℚ) c, Γ * G * Γ = Γ → ∑ i, (G *ᵥ Γ *ᵥ c) i • v i = ∑ i, c i • v i := fun G c p => sub_eq_zero.1
    (nd _ (sub_mem (s _) (s _)) fun y r => by
      obtain ⟨d, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 r
      rw [trace_mul_comm, sum_mul, trace_sum]
      exact sum_eq_zero fun j _ => by
        rw [smul_mul_assoc, trace_smul, mul_sub, trace_sub, t, t, mulVec_mulVec, mulVec_mulVec, p, sub_self, smul_zero])
  refine ⟨r, l, v, fun i => ∑ j, G i j • v j, ⟨fun i => Submodule.subset_span ⟨i, rfl⟩, fun i => s _, fun x p => ?_, fun x p => ?_⟩,
    fun i => ⟨m i, sum_mul_pow_eq_pow_mul_sum g l fun j => specializes_of_normalized_monomials g (rational_matrix_bound.smul (g2.rational_matrix_bound_base i j) ((h _ (m j)).mono (l := k + 3)).rational_matrix_bound_base)⟩⟩ <;>
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 p
  · refine (sum_congr rfl fun i _ => congrArg (· • v i) ?_).trans (z G c g1)
    rw [sum_mul, trace_sum]
    exact sum_congr rfl fun j _ => by rw [smul_mul_assoc, trace_smul, t]; rfl
  have y : Γᵀ = Γ := hΓ ▸ Matrix.ext fun i j => trace_mul_comm (v j) (v i)
  refine Eq.trans ?_ (z Gᵀ c (by simpa only [transpose_mul, y, Matrix.mul_assoc] using congrArg transpose g1))
  simp only [t]
  generalize Γ *ᵥ c = u
  simp only [smul_sum, smul_smul, mulVec, dotProduct, transpose_apply, sum_smul, mul_comm (u _)]
  exact sum_comm
theorem exists_bounded_basis_of_products (nd : Non_101 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, bounded_field_representation 0 Q s) : ∃ r ≤ Q, ∃ b b' : Fin r → M n ℚ,
    BoundedProjectionData (Algebra.adjoin ℚ S).toSubmodule b b' ∧ ∀ i, b i ∈ insert 1 S ^ (n * n) ∧ bounded_field_representation 7 Q (b i) ∧ bounded_field_representation 7 Q (b' i) := by
  obtain ⟨r, l, b, b', c, p⟩ := exists_bounded_basis_data g h_loc_20795 lin (transfer_local_bound_1 S) nd (det_scaled_evaluations_eq_smul g h_loc_20795 h)
  exact ⟨r, l, b, b', c, fun i => ⟨(p i).1, (det_scaled_evaluations_eq_smul g h_loc_20795 h _ (p i).1).mono, (p i).2⟩⟩
theorem theta_level_projection_bound (f : ThetaLevelHypotheses ψ a) {r : ℕ} (l : r ≤ Q) {b b' : Fin r → M n ℚ} (h : BoundedProjectionData (B a).toSubmodule b b') (p : ∀ i, bounded_field_representation 7 Q (b i) ∧ bounded_field_representation 7 Q (b' i)) :
    ∃ ν, (∑ k, (∑ i, b i * b k * b' i) * b' k) * ν = 1 ∧ (∀ x ∈ B a, Commute x ν) ∧ bounded_field_representation 13 Q ν := by
  obtain ⟨_, d, d', ν, c, n1, power_growth_estimate_of_le_pow⟩ := f.exists_fixed_tripotent_of_idempotent
  have e : ∑ k, (∑ i, b i * d k * b' i) * d' k = ∑ k, (∑ i, b i * b k * b' i) * b' k := by
    simpa [sum_mul] using c.analytic_growth_of_local_bounds h (LinearMap.mul ℚ _ ∘ₗ ∑ i, LinearMap.mulLeftRight ℚ (b i, b' i))
  simp only [c.projection_sum_independent_of_basis h, e] at n1
  obtain ⟨G, g1, g2⟩ := inv_mem_and_lie_automorphism g lin (common_zero_iff_of_span_eq h_loc_20795) (common_zero_iff_of_span_eq h_loc_20795) (sum_mul_pow_eq_pow_mul_sum g l fun k => local_number_field_estimate g h_loc_20795 (sum_mul_pow_eq_pow_mul_sum g l fun i =>
    local_number_field_estimate g h_loc_20795 (local_number_field_estimate g h_loc_20795 (p i).1 (p k).1) (p i).2.mono) (p k).2.mono)
  refine ⟨ν, n1, power_growth_estimate_of_le_pow, (?_ : G = ν) ▸ g2⟩
  have := congrArg (ν * · * ν) g1
  simp only [← mul_assoc, mul_eq_one_comm.1 n1, one_mul] at this
  rwa [mul_assoc, n1, mul_one] at this
theorem bounded_matrix_representation_of_adjoin (le : Algebra.adjoin ℚ S ≤ B a) (nd : Non_101 (Algebra.adjoin ℚ S).toSubmodule) (h : ∀ s ∈ S, bounded_field_representation 0 Q s) {x : M n ℚ}
    (p : x ∈ Algebra.adjoin ℚ S) (s : bounded_field_representation 15 Q x) {c : ℕ} (l : E 17 Q < c) (R : Type) [Ring R] [Algebra ℚ R] (Λ : Subring R)
    (κ : M n ℚ →ₗ[ℚ] R) (q : ℕ) (o : κ 1 = 1) (k : ∀ {x y}, x ∈ B a → y ∈ B a → κ (x * y) = κ x * κ y) (d : c.factorial ∣ q)
    (u : ∀ s ∈ S, q • κ s ∈ Λ) : q ^ c • κ x ∈ Λ := by
  obtain ⟨r, -, b, b', e, w⟩ := exists_bounded_basis_of_products g h_loc_20795 lin nd h
  rw [← e.e x p, map_sum, smul_sum]
  refine sum_mem fun i _ => ?_
  obtain ⟨z, hz⟩ := exists_denominator_in_power ((trace_bound_of_entry_bounds g h_loc_20795 (local_number_field_estimate g h_loc_20795 (w i).2.2.mono s)).2.trans l.le)
  obtain ⟨t, ht⟩ : c.factorial * q ^ (n * n) ∣ q ^ c := (Nat.mul_dvd_mul_right d _).trans
    ((pow_succ' q _).symm.dvd.trans (pow_dvd_pow q ((exists_alg_hom_of_relations 17 h_loc_20795).trans_lt l)))
  have := (set_pow_induction_1 (P := fun j x => x ∈ B a ∧ q ^ j • κ x ∈ Λ) ⟨one_mem _, by rw [pow_zero, one_smul, o]; exact one_mem _⟩ (fun j x s r p => by
    have v : s ∈ B a ∧ q • κ s ∈ Λ := r.elim (fun e => e ▸ ⟨one_mem _, o ▸ nsmul_mem (one_mem _) q⟩) fun e =>
      ⟨le (Algebra.subset_adjoin e), u s e⟩
    exact ⟨mul_mem p.1 v.1, by simpa only [k p.1 v.1, smul_mul_smul_comm, pow_succ] using mul_mem p.2 v.2⟩) _ _ (w i).1).2
  rw [ht, mul_comm, mul_smul, mul_smul, map_smul, smul_comm (q ^ (n * n)), ← smul_assoc c.factorial, hz, Int.cast_smul_eq_zsmul]
  exact nsmul_mem (zsmul_mem this z) t
theorem centralizer_mem_span {ι : Type} [Fintype ι] (c : Fintype.card ι * (n * n) ≤ Q) {s : ι → M n ℚ} (h : ∀ i, bounded_field_representation 0 Q (s i)) {x : M n ℚ}
    (p : x ∈ Subalgebra.centralizer ℚ (Set.range s)) :
    x ∈ Submodule.span ℚ {y | y ∈ Subalgebra.centralizer ℚ (Set.range s) ∧ bounded_field_representation 6 Q y} := by
  obtain ⟨A, hA⟩ : ∃ A : Matrix (ι × Fin n × Fin n) (Fin n × Fin n) ℚ,
    A = of fun i p => (s i.1 * single p.1 p.2 1 - single p.1 p.2 1 * s i.1 : M n ℚ) i.2.1 i.2.2 := ⟨_, rfl⟩
  have o : ∀ i j, bounded_field_representation 1 Q (single i j 1 : M n ℚ) := fun i j => specializes_of_normalized_monomials g (j := 0) fun _ _ => residue_subgroup.computable_ite _ residue_subgroup.tendsto_of_flat_valuation_transfer
  have c' : Fintype.card (ι × Fin n × Fin n) ≤ Q := by simpa using c
  obtain ⟨G, g1, g2⟩ := inv_mem_and_lie_automorphism g lin c' (by simpa using h_loc_20795) (A := A) (k := 3) (hA ▸ fun i p =>
    specializes_of_normalized_monomials g (rational_matrix_bound.fg_adjoin_and_is_transcendence_basis (local_number_field_estimate g h_loc_20795 (h _).mono (o _ _)).rational_matrix_bound_base (local_number_field_estimate g h_loc_20795 (o _ _) (h _).mono).rational_matrix_bound_base) (by omega) _ _)
  have a3 : bounded_field_representation 4 Q A := hA ▸ fun i p => (specializes_of_normalized_monomials g (rational_matrix_bound.fg_adjoin_and_is_transcendence_basis (local_number_field_estimate g h_loc_20795 (h _).mono (o _ _)).rational_matrix_bound_base (local_number_field_estimate g h_loc_20795 (o _ _) (h _).mono).rational_matrix_bound_base)).mono
    (by omega) _ _
  have measure_estimate_of_continuous_graph : ∀ y : M n ℚ, y ∈ Subalgebra.centralizer ℚ (Set.range s) ↔ A *ᵥ (fun p => y p.1 p.2) = 0 := fun y => by
    have : ∀ i, (A *ᵥ fun p => y p.1 p.2) i = (s i.1 * y - y * s i.1 : M n ℚ) i.2.1 i.2.2 := fun i => by
      have e : y = ∑ p : Fin n × Fin n, y p.1 p.2 • single p.1 p.2 (1 : ℚ) := by
        simpa [Fintype.sum_prod_type] using matrix_eq_sum_single y
      conv_rhs => rw [e]
      simp only [hA, mul_sum, sum_mul, mul_smul_comm, smul_mul_assoc, ← sum_sub_distrib, ← smul_sub, Matrix.sum_apply, Matrix.smul_apply,
        mulVec, dotProduct, of_apply, smul_eq_mul, mul_comm (y _ _)]
    exact ⟨fun r => funext fun i => (this i).trans (congrFun₂ (sub_eq_zero.2 (r _ ⟨i.1, rfl⟩)) _ _), fun r => Set.forall_mem_range.2
      fun i => sub_eq_zero.1 (Matrix.ext fun u v => (this (i, u, v)).symm.trans (congrFun r _))⟩
  obtain ⟨P, hP⟩ : ∃ P, P = 1 - G * A := ⟨_, rfl⟩
  have e1 : A * P = 0 := by rw [hP, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, g1, sub_self]
  have e2 : P *ᵥ (fun p => x p.1 p.2) = fun p => x p.1 p.2 := by
    rw [hP, sub_mulVec, one_mulVec, ← mulVec_mulVec, (measure_estimate_of_continuous_graph x).1 p, mulVec_zero, sub_zero]
  have spe_100 : bounded_field_representation 6 Q P := hP ▸ specializes_of_normalized_monomials g (rational_matrix_bound.fg_adjoin_and_is_transcendence_basis rational_matrix_bound.tendsto_of_flat_valuation_transfer (mul_comp_group_hom g c' g2 a3).rational_matrix_bound_base)
  rw [show x = ∑ q : Fin n × Fin n, x q.1 q.2 • of fun i j => P (i, j) q from Matrix.ext fun i j => (congrFun e2 (i, j)).symm.trans (by
    simp only [mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply, of_apply, smul_eq_mul, mul_comm (x _ _)])]
  exact sum_mem fun q _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨(measure_estimate_of_continuous_graph _).2 (funext fun i => congrFun₂ e1 i q), fun _ _ => spe_100 _ _⟩)

end finite_scale_index.PolynomialMatrixIntegrals
