import P.WeightedMatrixConditionDirectSum_M50401

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.ExactFibreBounds
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101 w_arith.AllDegreesForm_1
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace is_prime_residue

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} {n : ℕ}

def single_fiber_weight {ρ : Type} (j : Fin n) (c : ρ → ℝ≥0) : ρ × Fin n → ℝ≥0 :=
  fun q => if q.2 = j then c q.1 else 0

theorem single_fiber_weight_smul {ρ : Type} (j : Fin n) (t : ℝ≥0) (c : ρ → ℝ≥0) : single_fiber_weight j (t • c) =
    t • single_fiber_weight j c := by
  funext q
  simp only [single_fiber_weight, Pi.smul_apply, smul_eq_mul]
  split_ifs <;> simp

theorem weighted_fiber_pairing_eq_sum {ρ : Type} [Fintype ρ] [DecidableEq ρ] (κ : ℝ) (j : Fin n) (c d : ρ → ℝ≥0) :
    ∑ x, ∑ y, (single_fiber_weight j c x : ℝ) * number_field_zeta_condition.sum_100 ρ n κ x y * single_fiber_weight j d y =
      ((j : ℕ) + 1) * κ * ∑ r, (c r : ℝ) * d r := by
  rw [Finset.mul_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [Finset.sum_eq_single j (fun j' _ h => by simp [single_fiber_weight, h]) (by simp), Fintype.sum_prod_type,
    Finset.sum_eq_single r (fun r' _ h => by simp [number_field_zeta_condition.sum_100, Ne.symm h]) (by simp),
    Finset.sum_eq_single j (fun j' _ h => by simp [single_fiber_weight, h]) (by simp)]
  simp [single_fiber_weight, number_field_zeta_condition.sum_100]
  ring

omit [Fact p.Prime] in
theorem uniformization_left_restriction {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (V : B → characteristic_locus → ZMod (p ^ n))
    (hU : siegel_uniformization_1 fun ω α => Sum.elim Z V α ω) : siegel_uniformization_1 fun ω α => Z α ω := by
  let f : (A ⊕ B → ZMod (p ^ n)) →+ (A → ZMod (p ^ n)) :=
    { toFun := fun g a => g (Sum.inl a), map_zero' := rfl, map_add' := fun _ _ => rfl }
  exact hU.comp (PrimeLocalAnalysis.prime_condition_of_surjective f fun g => ⟨Sum.elim g 0, rfl⟩)

omit [NeZero p] in
theorem lifted_basis_update_row {A σ : Type} [Fintype σ] [DecidableEq σ] {w : Matrix σ A (witt_vector_ring p)}
    {α γ : σ}
    (hαγ : α ≠ γ) (s : witt_vector_ring p) (hw : IntegralDifferentialBasis w) : IntegralDifferentialBasis (w.updateRow α (w α + s • w γ)) := by
  rw [IntegralDifferentialBasis, Fintype.linearIndependent_iff] at hw ⊢
  intro g hg
  have row : ∀ x l, ((w.updateRow α (w α + s • w γ)) x l).coeff 0 =
      (w x l).coeff 0 + if x = α then s.coeff 0 * (w γ l).coeff 0 else 0 := fun x l => by
    by_cases hx : x = α
    · subst hx
      simp [WittVector.add_coeff_zero, WittVector.mul_coeff_zero]
    · simp [hx]
  have key := hw (g + Pi.single γ (g α * s.coeff 0)) (by
    rw [← hg]
    funext l
    simp only [row, Finset.sum_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul, add_mul, mul_add,
      Finset.sum_add_distrib, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true,
          Pi.single_apply,
      ite_mul, zero_mul]
    ring)
  have hα : g α = 0 := by simpa [Pi.single_apply, hαγ] using key α
  intro x
  by_cases hx : x = γ
  · subst hx
    simpa [hα] using key x
  · simpa [Pi.single_apply, hx] using key x

variable {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

theorem weight_zero_of_lifted_basis (hξ : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (hU : siegel_uniformization_1 fun ω α => Z α ω)
    (hw : IntegralDifferentialBasis w) :
    ξ Z w 0 = 0 := by
  simpa using hξ.smul Z w 0 0 hU hw

theorem coordinate_pullback_of_lifted_basis (hξ : SumPullbackCompatibility ζ ξ κ) {A σ ι : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (hU : siegel_uniformization_1 fun ω α => Z α ω)
    (hw : IntegralDifferentialBasis w)
    (s : Finset ι) (g : ι → σ × Fin n → ℝ≥0) :
    PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum s (fun x => ξ Z w (g x)) = ξ Z w (∑ x ∈ s, g x) := by
  have key : ∀ l : List ι, (l.map fun x => ξ Z w (g x)).foldr (· ⊞₂ ·) 0 = ξ Z w (l.map g).sum := by
    intro l
    induction l with
    | nil => exact (weight_zero_of_lifted_basis hξ Z w hU hw).symm
    | cons x l ih => rw [List.map_cons, List.foldr_cons, ih, List.map_cons, List.sum_cons,
                       hξ.add Z w _ _ hU hw]
  rw [PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum, key, Finset.sum_map_toList]

theorem lifted_basis_coordinate_relation (hξ : SumPullbackCompatibility ζ ξ κ) {A ρ : Type} [Fintype A] [DecidableEq A] [Fintype ρ]
    [DecidableEq ρ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (M : Matrix ρ A (witt_vector_ring p)) (hU : siegel_uniformization_1 fun ω α => Z α ω)
    (hM : IntegralDifferentialBasis M) (j : Fin n)
    (r : ρ) {v : A → witt_vector_ring p} (wed_100 : M r = v) :
    ξ Z M (single_fiber_weight j (Pi.single r 1)) = ξ Z (witt_row_matrix v) (Pi.single ((), j) 1) := by
  rw [hξ.sub Z M ⟨fun _ : Unit => r, fun _ _ _ => rfl⟩ _ hU hM ?_]
  · subst wed_100
    congr 1
    funext q
    obtain ⟨⟨⟩, j'⟩ := q
    show single_fiber_weight j (Pi.single r 1) (r, j') =
        (Pi.single ((), j) (1 : ℝ≥0) : Unit × Fin n → ℝ≥0) ((), j')
    simp [single_fiber_weight, Pi.single_apply]
  · rintro ⟨r', j'⟩ hr
    have : r' ≠ r := fun h => hr ⟨(), h.symm⟩
    simp [single_fiber_weight, this]

theorem witt_matrix_sum_pullback (hξ : SumPullbackCompatibility ζ ξ κ) {A B σ : Type} [Fintype A] [DecidableEq A] [Fintype B]
    [DecidableEq B]
    [Fintype σ] (Z : A → characteristic_locus → ZMod (p ^ n)) (V : B → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p))
    (a : σ × Fin n → ℝ≥0) (hU : siegel_uniformization_1 fun ω α => Sum.elim Z V α ω) (hw : IntegralDifferentialBasis w) :
    ξ Z w a = ξ (Sum.elim Z V) (Matrix.of fun s => Sum.elim (w s) 0) a := by
  let P : Matrix A (A ⊕ B) ℤ := Matrix.of fun α β => if β = Sum.inl α then 1 else 0
  have e : ∀ α ω, ∑ β, (P α β : ZMod (p ^ n)) * Sum.elim Z V β ω = Z α ω := fun α ω => by
    simp [P]
  have h := hξ.pull (Sum.elim Z V) P w a hU (by simp only [e]; exact uniformization_left_restriction Z V hU) hw
  simp only [e] at h
  rw [h]
  congr 1
  ext s β
  cases β <;> simp [P, Matrix.mul_apply]

theorem witt_coordinate_pullback (hξ : SumPullbackCompatibility ζ ξ κ) {A σ : Type} [Fintype A] [DecidableEq A] [Fintype σ]
    [DecidableEq σ]
    (Z : A → characteristic_locus → ZMod (p ^ n)) (w : Matrix σ A (witt_vector_ring p)) (a : σ × Fin n → ℝ≥0) (α : σ)
    (χ : σ → witt_vector_ring p)
    (hU : siegel_uniformization_1 fun ω α => Z α ω) (hw : IntegralDifferentialBasis w)
    (h_loc_9611 : ∀ γ m, norm_kronecker_eq_mul (fun j => a (α, j)) m ≤ norm_kronecker_eq_mul (fun j => a (γ, j)) m) (s : Finset σ)
    (hs : α ∉ s) :
    IntegralDifferentialBasis (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) ∧
      ξ Z (w.updateRow α (w α + ∑ γ ∈ s, χ γ • w γ)) a = ξ Z w a := by
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, add_zero, Matrix.updateRow_eq_self]
    exact ⟨hw, rfl⟩
  | @insert γ s hγ ih =>
    have eva_108 : α ≠ γ := fun h => hs (h ▸ Finset.mem_insert_self _ _)
    obtain ⟨hf, he⟩ := ih fun h => hs (Finset.mem_insert_of_mem h)
    have eq : w.updateRow α (w α + ∑ x ∈ insert γ s, χ x • w x) =
        (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)).updateRow α
          ((w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) α +
            ((p : witt_vector_ring p) ^ 0 * χ γ) • (w.updateRow α (w α + ∑ x ∈ s, χ x • w x)) γ) := by
      ext r x
      by_cases hr : r = α
      · subst hr
        simp [Finset.sum_insert hγ, Matrix.updateRow_ne eva_108.symm, Finset.sum_apply]
        ring_nf
      · simp [Matrix.updateRow_ne hr]
    rw [eq]
    refine ⟨?_, (hξ.finite_polynomial_system_estimate Z _ a α γ 0 (χ γ) eva_108 hU hf fun m => by simpa using h_loc_9611 γ m).trans he⟩
    simpa using lifted_basis_update_row eva_108 (χ γ) hf

def witt_index_indicator {A N L : Type} [DecidableEq N] (i : N) : A ⊕ N × L → witt_vector_ring p :=
  Sum.elim 0 fun q => if q.1 = i then 1 else 0

def conjugate_projector_intertwining {A N L : Type} [DecidableEq A] [DecidableEq N] [DecidableEq L] (k : L → A) (c : L → ℕ)
    (t : L → padic_matrix_set_transform p)
    (i : N) (l : L) : A ⊕ N × L → witt_vector_ring p :=
  Sum.elim (Pi.single (k l) ((p : witt_vector_ring p) ^ c l * WittVector.teichmuller p (t l)))
      (Pi.single (i, l) 1)

section Frames

variable {A : Type} [DecidableEq A] {L : ℕ} (k : Fin (L + 1) → A) (c : Fin (L + 1) → ℕ)
  (t : Fin (L + 1) → padic_matrix_set_transform p)

def witt_relation_matrix (N : ℕ) : Matrix (Option (Fin (N + 1) × Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1))
    (witt_vector_ring p) :=
  Matrix.of fun r => r.elim (Sum.elim (indexed_witt_coefficients k c t) 0) fun q =>
    if q.2 = Fin.last L then witt_index_indicator q.1 else conjugate_projector_intertwining k c t q.1 q.2

def exists_independent_subfamily_span_eq {N : ℕ} (i : Fin (N + 1)) (r : Option (Fin (L + 1))) :
    Option (Fin (N + 1) × Fin (L + 1)) :=
  r.elim (some (i, Fin.last L)) fun l => if l = Fin.last L then none else some (i, l)

omit [Fact p.Prime] [NeZero p] in
theorem row_embedding_injective {N : ℕ} (i : Fin (N + 1)) : Function.Injective (exists_independent_subfamily_span_eq (L := L) i) := by
  rintro (_ | l) (_ | l') h
  · rfl
  · simp only [exists_independent_subfamily_span_eq, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [exists_independent_subfamily_span_eq, Option.elim] at h
    split_ifs at h with h1
    simp_all
  · simp only [exists_independent_subfamily_span_eq, Option.elim] at h
    split_ifs at h with h1 h2 <;> simp_all

def augmented_witt_matrix {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_ring p) :=
  Matrix.of fun r => r.elim (witt_index_indicator i) fun l => if l =
      Fin.last L then Sum.elim (indexed_witt_coefficients k c t) 0 else conjugate_projector_intertwining k c t i l

def witt_block_matrix {N : ℕ} (i : Fin (N + 1)) :
    Matrix (Option (Fin (L + 1))) (A ⊕ Fin (N + 1) × Fin (L + 1)) (witt_vector_ring p) :=
  Matrix.of fun r => r.elim (witt_index_indicator i) (conjugate_projector_intertwining k c t i)

def indexed_witt_vector_1 (r : Option (Fin (L + 1))) : witt_vector_ring p :=
  r.elim 1 fun l => if l = Fin.last L then 0 else -1

omit [NeZero p] in
theorem restricted_witt_matrix_eq_submatrix {N : ℕ} (i : Fin (N + 1)) : augmented_witt_matrix k c t i =
    (witt_relation_matrix k c t N).submatrix (exists_independent_subfamily_span_eq i) id := by
  ext r x : 2
  rcases r with _ | l
  · simp [augmented_witt_matrix, witt_relation_matrix, exists_independent_subfamily_span_eq]
  · by_cases hl : l = Fin.last L <;> simp [augmented_witt_matrix, witt_relation_matrix, exists_independent_subfamily_span_eq, hl]

omit [NeZero p] in
theorem augmented_witt_row_relation {N : ℕ} (i : Fin (N + 1)) : witt_block_matrix k c t i =
    (augmented_witt_matrix k c t i).updateRow (some (Fin.last L))
    (augmented_witt_matrix k c t i (some (Fin.last L)) +
      ∑ γ ∈ Finset.univ.erase (some (Fin.last L)),
          (indexed_witt_vector_1 γ : witt_vector_ring p) • augmented_witt_matrix k c t i γ) := by
  rw [Finset.sum_erase _ (by simp [indexed_witt_vector_1])]
  have eva_108 : ∀ m : Fin L, Fin.last L ≠ m.castSucc := fun m => (Fin.castSucc_ne_last m).symm
  ext r x : 2
  rcases r with _ | l
  · simp [witt_block_matrix, augmented_witt_matrix, Matrix.updateRow_apply]
  · by_cases hl : l = Fin.last L
    · subst hl
      rcases x with a | ⟨i', l'⟩
      · simp [witt_block_matrix, augmented_witt_matrix, indexed_witt_vector_1, conjugate_projector_intertwining, witt_index_indicator, indexed_witt_coefficients, Fintype.sum_option,
            Finset.sum_apply,
          Fin.sum_univ_castSucc]
      · simp [witt_block_matrix, augmented_witt_matrix, indexed_witt_vector_1, conjugate_projector_intertwining, witt_index_indicator, Fintype.sum_option, Finset.sum_apply,
          Fin.sum_univ_castSucc, Pi.single_apply]
        by_cases hi : i' = i
        · subst hi
          induction l' using Fin.lastCases with
          | last => simp [eva_108]
          | cast m => simp [Fin.castSucc_inj, Finset.filter_eq, Fin.castSucc_ne_last]
        · simp [hi]
    · simp [witt_block_matrix, augmented_witt_matrix, hl, Matrix.updateRow_apply]

omit [NeZero p] in
theorem lifted_basis_witt_matrix (N : ℕ) (hw : IntegralDifferentialBasis (witt_row_matrix (indexed_witt_coefficients k c t))) :
    IntegralDifferentialBasis (witt_relation_matrix k c t N) := by
  have hw0 := LinearIndependent.ne_zero () hw
  unfold IntegralDifferentialBasis
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have ev : ∀ x, ∑ r, g r * (witt_relation_matrix k c t N r x).coeff 0 = 0 := fun x => by
    simpa [Finset.sum_apply] using congrFun hg x
  have h_loc_4613 : ∀ i, g (some (i, Fin.last L)) = 0 := fun i => by
    have := ev (Sum.inr (i, Fin.last L))
    rw [Fintype.sum_eq_single (some (i, Fin.last L))] at this
    · simpa [witt_relation_matrix, witt_index_indicator] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [witt_relation_matrix]
      · by_cases hl : l' = Fin.last L
        · subst hl
          have hi : i' ≠ i := fun h => hr (h ▸ rfl)
          simp [witt_relation_matrix, witt_index_indicator, Ne.symm hi]
        · simp [witt_relation_matrix, conjugate_projector_intertwining, hl]
  have h_loc_17243 : ∀ i (m : Fin L), g (some (i, m.castSucc)) = 0 := fun i m => by
    have := ev (Sum.inr (i, m.castSucc))
    rw [Fintype.sum_eq_single (some (i, m.castSucc))] at this
    · simpa [witt_relation_matrix, conjugate_projector_intertwining, Fin.castSucc_ne_last] using this
    · rintro (_ | ⟨i', l'⟩) hr
      · simp [witt_relation_matrix]
      · by_cases hl : l' = Fin.last L
        · subst hl
          by_cases hi : i' = i
          · subst hi
            simp [h_loc_4613]
          · simp [witt_relation_matrix, witt_index_indicator, Ne.symm hi]
        · have hq : (i, m.castSucc) ≠ (i', l') := fun h => hr (h ▸ rfl)
          simp [witt_relation_matrix, conjugate_projector_intertwining, hl, Pi.single_eq_of_ne hq]
  have hsome : ∀ q, g (some q) = 0 := by
    rintro ⟨i, l⟩
    induction l using Fin.lastCases with
    | last => exact h_loc_4613 i
    | cast m => exact h_loc_17243 i m
  have hnone : g none = 0 := by
    by_contra h
    refine hw0 (funext fun a => ?_)
    have := ev (Sum.inl a)
    simpa [Fintype.sum_option, hsome, witt_relation_matrix, witt_row_matrix, h] using this
  rintro (_ | q)
  · exact hnone
  · exact hsome q

def optional_index_weight_1 (N : ℕ) (i : Fin (N + 1)) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun q => if q.1 = i then 1 else 0

def optional_grid_weight (N : ℕ) : Option (Fin (N + 1) × Fin (L + 1)) → ℝ≥0 :=
  fun r => r.elim 1 fun _ => ((N + 1 : ℕ) : ℝ≥0)⁻¹

omit [Fact p.Prime] [NeZero p] in
theorem normalized_fiber_weight_sum (N : ℕ) (j : Fin n) :
    ∑ i, single_fiber_weight j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • optional_index_weight_1 (L := L) N i) = single_fiber_weight j (optional_grid_weight N) := by
  funext ⟨r, j'⟩
  simp only [single_fiber_weight, Finset.sum_apply]
  by_cases h : j' = j
  · rcases r with _ | ⟨i', l⟩
    · simp [h, optional_index_weight_1, optional_grid_weight]
    · simp [h, optional_index_weight_1, optional_grid_weight]
  · simp [h]

variable {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

theorem lifted_basis_weight_bound_1 (hξ : SumPullbackCompatibility ζ ξ κ) [Fintype A] (Z : A → characteristic_locus → ZMod (p ^ n)) {N : ℕ}
    (V : Fin (N + 1) × Fin (L + 1) → characteristic_locus → ZMod (p ^ n)) (j : Fin n)
    (hU : siegel_uniformization_1 fun ω α => Sum.elim Z V α ω)
    (hw : IntegralDifferentialBasis (witt_row_matrix (indexed_witt_coefficients k c t))) (i : Fin (N + 1)) :
    local_residue_sum ξ Z V k c t j i = ξ (Sum.elim Z V) (witt_relation_matrix k c t N) (single_fiber_weight j (optional_index_weight_1 N i)) := by
  have hB := lifted_basis_witt_matrix k c t N hw
  have hF : IntegralDifferentialBasis (augmented_witt_matrix k c t i) := by
    rw [restricted_witt_matrix_eq_submatrix]
    exact hB.comp _ (row_embedding_injective i)
  obtain ⟨hG, h_loc_10555⟩ := witt_coordinate_pullback hξ (Sum.elim Z V) (augmented_witt_matrix k c t i) (single_fiber_weight j 1)
      (some (Fin.last L)) indexed_witt_vector_1
    hU hF (fun _ _ => by simp [single_fiber_weight]) (Finset.univ.erase (some (Fin.last L)))
        (Finset.notMem_erase _ _)
  rw [← augmented_witt_row_relation] at hG h_loc_10555
  have height_bihomogeneous_le : (fun l => ξ (Sum.elim Z V) (witt_row_matrix (conjugate_projector_intertwining k c t i l)) (Pi.single ((), j) 1)) =
      fun l => ξ (Sum.elim Z V) (witt_block_matrix k c t i) (single_fiber_weight j (Pi.single (some l) 1)) :=
    funext fun l => (lifted_basis_coordinate_relation hξ _ _ hU hG j (some l) (v := conjugate_projector_intertwining k c t i l) rfl).symm
  change ξ (Sum.elim Z V) (witt_row_matrix (witt_index_indicator i)) (Pi.single ((), j) 1) ⊞₂
    PrimeLocalAnalysis.prime_power_fiber_scaling_finset_sum Finset.univ (fun l =>
        ξ (Sum.elim Z V) (witt_row_matrix (conjugate_projector_intertwining k c t i l)) (Pi.single ((), j) 1)) = _
  rw [height_bihomogeneous_le, ← lifted_basis_coordinate_relation hξ _ _ hU hG j none (v := witt_index_indicator i) rfl, coordinate_pullback_of_lifted_basis hξ _ _ hU hG,
      ← hξ.add _ _ _ _ hU hG]
  have hsum : single_fiber_weight j (Pi.single none 1) + ∑ l, single_fiber_weight j (Pi.single (some l) 1) =
      single_fiber_weight j (1 : Option (Fin (L + 1)) → ℝ≥0) := by
    funext ⟨r, j'⟩
    simp only [single_fiber_weight, Pi.add_apply, Finset.sum_apply]
    by_cases h : j' = j
    · rcases r with _ | l <;> simp [h, Pi.single_apply]
    · simp [h]
  rw [hsum, h_loc_10555, hξ.sub _ (witt_relation_matrix k c t N) ⟨exists_independent_subfamily_span_eq i, row_embedding_injective i⟩ _ hU hB ?_]
  · congr 1
    · exact restricted_witt_matrix_eq_submatrix k c t i
    funext ⟨r, j'⟩
    show single_fiber_weight j 1 (r, j') = single_fiber_weight j (optional_index_weight_1 N i) (exists_independent_subfamily_span_eq i r, j')
    by_cases h : j' = j
    · rcases r with _ | l
      · simp [single_fiber_weight, optional_index_weight_1, exists_independent_subfamily_span_eq, h]
      · by_cases hl : l = Fin.last L <;> simp [single_fiber_weight, optional_index_weight_1, exists_independent_subfamily_span_eq, h, hl]
    · simp [single_fiber_weight, h]
  · rintro ⟨r, j'⟩ hr
    rcases r with _ | ⟨i', l⟩
    · exact absurd ⟨some (Fin.last L), by simp [exists_independent_subfamily_span_eq]⟩ hr
    · by_cases hi : i' = i
      · subst hi
        by_cases hl : l = Fin.last L
        · exact absurd ⟨none, by simp [exists_independent_subfamily_span_eq, hl]⟩ hr
        · exact absurd ⟨some l, by simp [exists_independent_subfamily_span_eq, hl]⟩ hr
      · simp [single_fiber_weight, optional_index_weight_1, hi]

end Frames

end is_prime_residue

open is_prime_residue in
theorem prime_residue_holds : is_prime_residue := by
  intro p _ _ W n ζ ξ κ hξ A _ _ Z N L V k c t j hU hw
  obtain ⟨L, rfl⟩ : ∃ L', L = L' + 1 := by
    rcases L with _ | L
    · exact absurd (funext fun a => by simp [witt_row_matrix, indexed_witt_coefficients]) (LinearIndependent.ne_zero () hw)
    · exact ⟨L, rfl⟩
  have hB := lifted_basis_witt_matrix k c t N hw
  have h_loc_24996 : (fun i => ((N + 1 : ℕ) : ℝ≥0)⁻¹ • local_residue_sum ξ Z V k c t j i) =
      fun i => ξ (Sum.elim Z V) (witt_relation_matrix k c t N) (single_fiber_weight j (((N + 1 : ℕ) : ℝ≥0)⁻¹ • optional_index_weight_1 N i)) :=
    funext fun i => by rw [lifted_basis_weight_bound_1 k c t hξ Z V j hU hw i, single_fiber_weight_smul, hξ.smul _ _ _ _ hU hB]
  rw [h_loc_24996, coordinate_pullback_of_lifted_basis hξ _ _ hU hB, normalized_fiber_weight_sum,
    (witt_matrix_sum_pullback hξ Z V _ _ hU hw).trans (lifted_basis_coordinate_relation hξ _ _ hU hB j none
        (v := Sum.elim (indexed_witt_coefficients k c t) 0) rfl).symm,
    dist_sq_eq_symm_integral, ← pairing_self_eq_norm_sq, ← pairing_self_eq_norm_sq, hξ.gram _ _ _ _ hU hB, hξ.gram _ _ _ _ hU hB,
        hξ.gram _ _ _ _ hU hB,
    weighted_fiber_pairing_eq_sum, weighted_fiber_pairing_eq_sum, weighted_fiber_pairing_eq_sum]
  apply le_of_eq
  simp [Fintype.sum_option, optional_grid_weight, Pi.single_apply]
  field_simp
  ring

end w_arith.AllDegreesForm_1.ExactFibreBounds
