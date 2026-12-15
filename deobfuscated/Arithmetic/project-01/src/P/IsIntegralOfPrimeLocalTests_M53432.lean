import P.WeightedIrreducibilityBounds_M34828

set_option autoImplicit false
noncomputable section
namespace UniformBounds_1.UniformPolynomialBounds
open MvPolynomial hiding funext
open evaluation_unit_subgroup.PolynomialLocusMeasures (IsSymplecticLatticeComparison has_normalized_inverse_data root_algebra_compatibility theta_stabilizer_action_norm_bound)
variable {k ι σ κ F : Type} [Field k]

section
variable [CommRing F] [Algebra k F] (y : σ → F)
def is_dependent_over_set (t : F) : Prop := ∃ P : MvPolynomial (Option σ) k, P ≠ 0 ∧ aeval (fun o : Option σ => o.elim t y) P = 0

theorem opt (t : F) (P : MvPolynomial (Option σ) k) :
    (optionEquivLeft k σ P).eval₂ (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom t = aeval (fun o : Option σ => o.elim t y) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, Polynomial.eval₂_mul, hp] <;> simp

theorem polynomial_expression_bound_map_of_monomials [Fintype ι] (t : ι → F) (a : ι → σ) (h : ∀ i, is_dependent_over_set (k := k) y (t i)) : is_dependent_over_set (k := k) y (∑ i, y (a i) * t i) := by
  let _ := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom.toAlgebra
  obtain ⟨p, p0, hp⟩ : ∑ i, y (a i) * t i ∈ Subalgebra.algebraicClosure (MvPolynomial σ k) F := sum_mem fun i _ => mul_mem
    (aeval_X (R := k) y (a i) ▸ Subalgebra.algebraMap_mem _ (X (a i)))
    ((h i).elim fun P hP => ⟨_, (map_ne_zero_iff _ (optionEquivLeft k σ).injective).2 hP.1, (opt y _ P).trans hP.2⟩)
  obtain ⟨P, rfl⟩ := (optionEquivLeft k σ).surjective p
  exact ⟨P, fun e => p0 (e ▸ map_zero _), (opt y _ P).symm.trans hp⟩

theorem isi_100 [IsDomain F] {t : F} (h : is_dependent_over_set (k := k) y t) (S : MvPolynomial (Option σ) k) (hS : aeval (fun o : Option σ => o.elim t y) S ≠ 0) :
    ∃ c : MvPolynomial σ k, c ≠ 0 ∧ aeval (fun o : Option σ => o.elim t y) S ∣ aeval y c := by
  let _ := (aeval y : MvPolynomial σ k →ₐ[k] F).toRingHom.toAlgebra
  obtain ⟨P, p0, hp⟩ := h
  have : IsAlgebraic (MvPolynomial σ k) (aeval (fun o : Option σ => o.elim t y) S) := by
    rw [← opt]
    exact Algebra.adjoin_le (S := Subalgebra.algebraicClosure (MvPolynomial σ k) F) (Set.singleton_subset_iff.2
      ⟨_, (map_ne_zero_iff _ (optionEquivLeft k σ).injective).2 p0, (opt y _ P).trans hp⟩) (Polynomial.aeval_mem_adjoin_singleton _ t)
  exact this.exists_nonzero_dvd (mem_nonZeroDivisors_of_ne_zero hS)
end

theorem exists_residue_specialization {R S : MvPolynomial (Option σ) k} (hR : Prime R) (h : ¬ R ∣ S) : ∃ c : MvPolynomial σ k, c ≠ 0 ∧ ∃ a b, rename some c = a * R + S * b := by
  have := (Ideal.span_singleton_prime hR.ne_zero).2 hR
  let π := Ideal.Quotient.mkₐ k (Ideal.span {R})
  have e : aeval (fun o : Option σ => o.elim (π (X none)) fun j => π (X (some j))) = π := algHom_ext fun o => by cases o <;> exact aeval_X _ _
  obtain ⟨c, c0, b, hb⟩ := isi_100 (fun j => π (X (some j))) (t := π (X none)) ⟨R, hR.ne_zero, by
    rw [e]; exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self R)⟩ S (by
    rw [e]; exact fun a => h (Ideal.mem_span_singleton.1 (Ideal.Quotient.eq_zero_iff_mem.1 a)))
  obtain ⟨b, rfl⟩ := Ideal.Quotient.mkₐ_surjective k _ b
  have e' : aeval (fun j => π (X (some j))) c = π (rename some c) := by
    conv_rhs => rw [← e, aeval_rename]
    rfl
  rw [e, e', ← map_mul] at hb
  obtain ⟨a, ha⟩ := Ideal.mem_span_singleton'.1 (Ideal.Quotient.eq.1 hb)
  exact ⟨c, c0, a, b, by rw [ha, sub_add_cancel]⟩

theorem finrank_adjoin_le_card_of_galois_labels (f : σ → MvPolynomial κ k) {e : ℕ} (h : ∀ i, (f i).totalDegree ≤ e) (P : MvPolynomial σ k) :
    (aeval f P).totalDegree ≤ P.totalDegree * e := by
  rw [aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [algebraMap_eq, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans ((Finset.sum_le_sum fun i _ => (totalDegree_pow _ _).trans (Nat.mul_le_mul_left _ (h i))).trans ?_)
  rw [← Finset.sum_mul]
  exact Nat.mul_le_mul_right _ (le_totalDegree hd)

theorem ev (f : σ → MvPolynomial κ k) (x : κ → k) (P : MvPolynomial σ k) : eval x (aeval f P) = eval (fun i => eval x (f i)) P :=
  comp_aeval_apply f (aeval x) P

theorem localized_indicator_weight_sub_eq {a : MvPolynomial σ k} (h0 : a ≠ 0) (h : ¬ IsUnit a) : 0 < a.totalDegree := Nat.pos_of_ne_zero fun e => by
  rw [totalDegree_eq_zero_iff_eq_C] at e
  rw [e] at h h0
  exact h ((Ne.isUnit fun z => h0 (by rw [z, C_0])).map C)

theorem aev_100 (i : σ) (a : MvPolynomial σ k) : (pderiv i a).totalDegree ≤ a.totalDegree - 1 := Finset.sup_le fun m hm => by
  have := le_totalDegree (mem_support_iff.2 (left_ne_zero_of_mul ((coeff_pderiv a m).symm.trans_ne (mem_support_iff.1 hm))))
  rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl] at this
  exact Nat.le_sub_one_of_lt this

theorem exists_embedding_transcendental_image [CharZero k] {R : MvPolynomial (Option σ) k} (h : pderiv none R = 0) : ∃ c, rename some c = R := by
  refine exists_rename_eq_of_vars_subset_range R _ (Option.some_injective σ) ?_
  rintro (_ | j) hj
  · obtain ⟨d, hd, h0⟩ := (mem_vars_iff_mem_support _).1 hj
    obtain ⟨m, rfl⟩ := le_iff_exists_add'.1 (Finsupp.single_le_iff.2 (Nat.one_le_iff_ne_zero.2 (Finsupp.mem_support_iff.1 h0)))
    have := coeff_pderiv (i := none) R m
    rw [h] at this
    exact absurd this.symm (mul_ne_zero (mem_support_iff.1 hd) (Nat.cast_add_one_ne_zero _))
  · exact ⟨j, rfl⟩

def OrthogonalParitySystem (δ : ℕ) (Z : Set (ι → k)) : Prop := ∀ x, (∀ A : MvPolynomial ι k, A.totalDegree ≤ δ → (∀ y ∈ Z, eval y A = 0) → eval x A = 0) → x ∈ Z
def PairedRepresentationBounds (B : ℕ) (Z : Set (ι → k)) : Prop := ∃ 𝒵 : Set (Set (ι → k)), 𝒵.encard ≤ B ∧ ⋃₀ 𝒵 = Z ∧ ∀ W ∈ 𝒵, root_algebra_compatibility W ∧ OrthogonalParitySystem B W

section
variable {Z W : Set (ι → k)} {B B' : ℕ}
theorem OrthogonalParitySystem.mono (h : OrthogonalParitySystem B Z) (l : B ≤ B') : OrthogonalParitySystem B' Z := fun x hx => h x fun A hA => hx A (hA.trans l)
theorem PairedRepresentationBounds.mono (h : PairedRepresentationBounds B Z) (l : B ≤ B') : PairedRepresentationBounds B' Z := h.imp fun _ a => ⟨a.1.trans (Nat.cast_le.2 l), a.2.1, fun W hW => (a.2.2 W hW).imp_right (·.mono l)⟩
theorem PairedRepresentationBounds.aeval_zero_of_universal_vanishing (h : ∀ x, x ∉ Z) : PairedRepresentationBounds B Z := ⟨∅, by simp, Set.sUnion_empty.trans (Set.eq_empty_of_forall_notMem h).symm, fun _ a => a.elim⟩
theorem PairedRepresentationBounds.homogeneous_ideal_linear_specialization (h : PairedRepresentationBounds B Z) (h' : PairedRepresentationBounds B' W) : PairedRepresentationBounds (B + B') (Z ∪ W) := by
  obtain ⟨a, a1, a2, a3⟩ := h
  obtain ⟨b, evr_100, blm_100, def_100⟩ := h'
  exact ⟨a ∪ b, (Set.encard_union_le _ _).trans (Nat.cast_add (R := ℕ∞) B B' ▸ add_le_add a1 evr_100), by rw [Set.sUnion_union, a2, blm_100], fun V hV => hV.elim
    (fun h => (a3 V h).imp_right (·.mono (Nat.le_add_right _ _))) fun h => (def_100 V h).imp_right (·.mono (Nat.le_add_left _ _))⟩
end

variable [Fintype ι]
theorem prime_degree_bounds_map_cast_int_matrix [IsAlgClosed k] [Fintype σ] [Fintype κ] (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound) (D : ℕ) : ∃ c, ∀ (Z : Set (ι → k)) (w : MvPolynomial (ι ⊕ σ) k) (f : κ → MvPolynomial (ι ⊕ σ) k),
    OrthogonalParitySystem D Z → w.totalDegree ≤ D → (∀ j, (f j).totalDegree ≤ D) → has_normalized_inverse_data c {z | ∃ x ∈ Z, ∃ s, eval (Sum.elim x s) w ≠ 0 ∧ z = fun j => eval (Sum.elim x s) (f j)} := by
  obtain ⟨c, hc⟩ := exists_uniform_lattice_bound_1 k ((ι ⊕ σ) ⊕ κ) κ (D + 1)
  refine ⟨c, fun Z w f int_109 hw hf => ?_⟩
  have := hc ({A : MvPolynomial ι k // A.totalDegree ≤ D ∧ ∀ y ∈ Z, eval y A = 0} ⊕ κ) .inr
    (Sum.elim (fun A => rename (.inl ∘ .inl) A.1) fun j => X (.inr j) - rename .inl (f j)) (rename .inl w) (by
      rintro (A | j)
      · exact (totalDegree_rename_le _ _).trans (A.2.1.trans D.le_succ)
      · exact (totalDegree_sub _ _).trans (max_le ((totalDegree_X _).le.trans (Nat.le_add_left _ _))
          ((totalDegree_rename_le _ _).trans ((hf j).trans D.le_succ)))) ((totalDegree_rename_le _ _).trans (hw.trans D.le_succ))
  convert this using 1
  ext z
  constructor
  · rintro ⟨x, hx, s, h0, rfl⟩
    refine ⟨Sum.elim (Sum.elim x s) _, ⟨?_, (eval_rename _ _ _).trans_ne h0⟩, rfl⟩
    rintro (A | j)
    · exact (eval_rename _ _ _).trans (A.2.2 x hx)
    · simp [eval_rename]
  · rintro ⟨v, ⟨h1, h2⟩, rfl⟩
    refine ⟨(v ∘ .inl) ∘ .inl, int_109 _ fun A a b => by simpa only [Sum.elim_inl, eval_rename, Function.comp_assoc] using h1 (.inl ⟨A, a, b⟩), (v ∘ .inl) ∘ .inr, ?_⟩
    rw [Sum.elim_comp_inl_inr]
    exact ⟨(eval_rename _ _ _).symm.trans_ne h2, funext fun j => by simpa [eval_rename, sub_eq_zero] using h1 (.inr j)⟩

variable [DecidableEq ι] (u : Finset ι)
def gen {A : Type} [CommRing A] (x : ι → A) (s : ι ⊕ ι → A) : Option (ι ⊕ ι) → A
  | none => ∑ i, s (.inr i) * x i
  | some (.inl i) => if i ∈ u then x i else s (.inl i)
  | some (.inr i) => s (.inr i)
theorem map_gen {A A' : Type} [CommRing A] [CommRing A'] (f : A →+* A') (x : ι → A) (s : ι ⊕ ι → A) :
    (fun o => f (gen u x s o)) = gen u (fun i => f (x i)) fun j => f (s j) := by
  funext o
  rcases o with _ | i | i <;> simp [gen, apply_ite f]
theorem total_degree_gen_le_two (x : ι → MvPolynomial κ k) (s : ι ⊕ ι → MvPolynomial κ k) (hx : ∀ i, (x i).totalDegree ≤ 1) (hs : ∀ j, (s j).totalDegree ≤ 1) (o) :
    (gen u x s o).totalDegree ≤ 2 := by
  rcases o with _ | i | i
  · exact totalDegree_finsetSum_le fun i _ => (totalDegree_mul _ _).trans (Nat.add_le_add (hs _) (hx _))
  · rw [gen]
    split_ifs
    exacts [(hx _).trans one_le_two, (hs _).trans one_le_two]
  · exact (hs _).trans one_le_two
def zero_free_polydisc_iff_ring_bifiltration (x : ι → k) : MvPolynomial (Option (ι ⊕ ι)) k →ₐ[k] MvPolynomial (ι ⊕ ι) k := aeval (gen u (fun i => C (x i)) X)
def linear_transform_condition (Z : Set (ι → k)) : Prop := ∃ c : MvPolynomial (ι ⊕ ι) k, c ≠ 0 ∧ ∀ x ∈ Z, zero_free_polydisc_iff_ring_bifiltration u x (rename some c) = 0

theorem translate_eq_zero_iff_eval_gen [Infinite k] (x : ι → k) (S : MvPolynomial (Option (ι ⊕ ι)) k) : zero_free_polydisc_iff_ring_bifiltration u x S = 0 ↔ ∀ s, eval (gen u x s) S = 0 := by
  rw [MvPolynomial.funext_iff]
  simp only [zero_free_polydisc_iff_ring_bifiltration, ev, map_gen, eval_C, eval_X, map_zero]

theorem translated_vanishing_of_degree_test [Infinite k] {Z : Set (ι → k)} {S : MvPolynomial (Option (ι ⊕ ι)) k} (h : ∀ y ∈ Z, zero_free_polydisc_iff_ring_bifiltration u y S = 0) {x : ι → k}
    (hx : ∀ A : MvPolynomial ι k, A.totalDegree ≤ S.totalDegree * 2 → (∀ y ∈ Z, eval y A = 0) → eval x A = 0) : zero_free_polydisc_iff_ring_bifiltration u x S = 0 := by
  refine (translate_eq_zero_iff_eval_gen u x S).2 fun s => ?_
  have := hx _ (finrank_adjoin_le_card_of_galois_labels _ (total_degree_gen_le_two u X (fun j => C (s j)) (fun i => (totalDegree_X i).le) fun j => (totalDegree_C _).le.trans zero_le_one) S)
  simp only [ev, map_gen, eval_C, eval_X] at this
  exact this fun y hy => (translate_eq_zero_iff_eval_gen u y S).1 (h y hy) s

theorem value_direct_sum_ge_log_card (x : ι → k) (i : ι) (P : MvPolynomial (Option (ι ⊕ ι)) k) :
    pderiv (.inr i) (zero_free_polydisc_iff_ring_bifiltration u x P) = zero_free_polydisc_iff_ring_bifiltration u x (pderiv (some (.inr i)) P) + C (x i) * zero_free_polydisc_iff_ring_bifiltration u x (pderiv none P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [zero_free_polydisc_iff_ring_bifiltration]
  | add p q hp hq => simp only [map_add, hp, hq]; ring
  | mul_X p o hp =>
    have : pderiv (.inr i) (zero_free_polydisc_iff_ring_bifiltration u x (X o)) = zero_free_polydisc_iff_ring_bifiltration u x (pderiv (some (.inr i)) (X o)) + C (x i) * zero_free_polydisc_iff_ring_bifiltration u x (pderiv none (X o)) := by
      rcases o with _ | j | j
      · simp [zero_free_polydisc_iff_ring_bifiltration, gen, Pi.single_apply]
      · by_cases h : j ∈ u <;> simp [zero_free_polydisc_iff_ring_bifiltration, gen, h]
      · by_cases h : j = i <;> simp [zero_free_polydisc_iff_ring_bifiltration, gen, h]
    simp only [map_mul, map_add, Derivation.leibniz, smul_eq_mul, hp, this]
    ring

theorem clear (R : MvPolynomial (Option (ι ⊕ ι)) k) (A : MvPolynomial ι k) :
    ∃ (n : ℕ) (S : MvPolynomial (Option (ι ⊕ ι)) k), ∀ x, zero_free_polydisc_iff_ring_bifiltration u x R = 0 → zero_free_polydisc_iff_ring_bifiltration u x S = zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ^ n * C (eval x A) := by
  induction A using MvPolynomial.induction_on with
  | C a => exact ⟨0, C a, fun x _ => by simp [zero_free_polydisc_iff_ring_bifiltration]⟩
  | add p q hp hq =>
    obtain ⟨n, S, h⟩ := hp
    obtain ⟨m, T, g⟩ := hq
    exact ⟨n + m, pderiv none R ^ m * S + pderiv none R ^ n * T, fun x hx => by simp only [map_add, map_mul, map_pow, h x hx, g x hx]; ring⟩
  | mul_X p i hp =>
    obtain ⟨n, S, h⟩ := hp
    refine ⟨n + 1, S * -pderiv (some (.inr i)) R, fun x hx => ?_⟩
    have := value_direct_sum_ge_log_card u x i R
    rw [hx, map_zero] at this
    simp only [map_mul, map_neg, h x hx, eval_X, neg_eq_of_add_eq_zero_right this.symm]
    ring

theorem minimal_relation_of_independent_eval {Z : Set (ι → k)} {R : MvPolynomial (Option (ι ⊕ ι)) k} (hR : Prime R) (h : ∀ x ∈ Z, zero_free_polydisc_iff_ring_bifiltration u x R = 0 ∧ zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0)
    (d : ¬ linear_transform_condition u Z) : root_algebra_compatibility Z := by
  refine ⟨by_contra fun e => d ⟨1, one_ne_zero, fun x hx => (e ⟨x, hx⟩).elim⟩, fun A B hAB => ?_⟩
  choose n S e using clear u R
  have f : ∀ A, R ∣ S A → ∀ x ∈ Z, eval x A = 0 := fun A ⟨b, hb⟩ x hx => by
    have := e A x (h x hx).1
    rw [hb, map_mul, (h x hx).1, zero_mul] at this
    exact C_eq_zero.1 ((mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero _ (h x hx).2))
  refine (hR.dvd_or_dvd (by_contra fun c => d ((exists_residue_specialization hR c).imp fun c ⟨c0, a, b, hc⟩ => ⟨c0, fun x hx => ?_⟩))).imp (f A) (f B)
  rw [hc, map_add, map_mul, map_mul, map_mul, (h x hx).1, e A x (h x hx).1, e B x (h x hx).1, mul_mul_mul_comm, ← C_mul, ← map_mul, hAB x hx]
  simp

theorem rel {Z : Set (ι → k)} (h : ∀ i ∉ u, linear_transform_condition (insert i u) Z) : ∃ R, R ≠ 0 ∧ ∀ x ∈ Z, zero_free_polydisc_iff_ring_bifiltration u x R = 0 := by
  have is_term_eval_section : ∀ (v : Option (ι ⊕ ι) → Z → MvPolynomial (ι ⊕ ι) k) (P : MvPolynomial (Option (ι ⊕ ι)) k) x, aeval v P x = aeval (fun o => v o x) P :=
    fun v P x => comp_aeval_apply v (Pi.evalAlgHom k _ x) P
  obtain ⟨R, tendsto_inv_pow_at_top_zero, hR⟩ := polynomial_expression_bound_map_of_monomials (k := k) (fun j (x : Z) => gen u (fun i => C (x.1 i)) (X (R := k)) (some j)) (fun i x => C (x.1 i)) .inr fun i => by
    by_cases hi : i ∈ u
    · exact ⟨X none - X (some (.inl i)), sub_ne_zero.2 (X_injective.ne (by simp)), funext fun x => by simp [gen, hi]⟩
    obtain ⟨c, c0, hc⟩ := h i hi
    refine ⟨rename (fun j => if j = .inl i then none else some j) c, (map_ne_zero_iff _ (rename_injective _ fun a b e => by grind)).2 c0, funext fun x => ?_⟩
    rw [is_term_eval_section, Pi.zero_apply, ← hc x.1 x.2, zero_free_polydisc_iff_ring_bifiltration, aeval_rename, aeval_rename]
    refine congrArg (aeval · c) (funext ?_)
    rintro (j | j)
    · by_cases e : j = i <;> simp [gen, e]
    · simp [gen]
  refine ⟨R, tendsto_inv_pow_at_top_zero, fun x hx => Eq.trans (congrArg (aeval · R) (funext fun o => ?_)) ((is_term_eval_section _ R ⟨x, hx⟩).symm.trans (congrFun hR _))⟩
  cases o
  · simp [gen]
  · rfl

variable [IsAlgClosed k] [CharZero k] (exists_uniform_lattice_bound_1 : theta_stabilizer_action_norm_bound)
include exists_uniform_lattice_bound_1
theorem paired_bounds_of_parity_reduction (p : Set (ι → k) → Prop) (hp : ∀ Z W, W ⊆ Z → p Z → p W) (H : ∀ δ, ∃ B, ∀ Z, OrthogonalParitySystem δ Z → p Z → linear_transform_condition u Z → PairedRepresentationBounds B Z) (c : ℕ) :
    ∀ δ, ∃ B, ∀ Z R, OrthogonalParitySystem δ Z → p Z → R ≠ 0 → R.totalDegree < c → (∀ x ∈ Z, zero_free_polydisc_iff_ring_bifiltration u x R = 0) → PairedRepresentationBounds B Z := by
  induction c with
  | zero => exact fun _ => ⟨0, fun _ _ _ _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ c ih =>
    intro δ
    obtain ⟨vector_submodule_of_matrix, h1⟩ := ih (δ + c * 2)
    obtain ⟨e, he⟩ := prime_degree_bounds_map_cast_int_matrix (k := k) (ι := ι) (σ := ι ⊕ ι) (κ := ι) exists_uniform_lattice_bound_1 (δ + c * 2 + 1)
    obtain ⟨differential_field_condition_11, h2⟩ := H e
    obtain ⟨constantZero_1, h0⟩ := H δ
    refine ⟨constantZero_1 + vector_submodule_of_matrix + differential_field_condition_11 + e + 1 + vector_submodule_of_matrix, fun Z R int_109 h_lt_1165 tendsto_inv_pow_at_top_zero hc hR => ?_⟩
    have sub : ∀ S, S ≠ 0 → S.totalDegree < c → PairedRepresentationBounds vector_submodule_of_matrix {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x S = 0} := fun S s0 hS => h1 _ S
      (fun x hx => ⟨int_109 x fun A a b => hx A (by omega) fun y hy => b y hy.1, translated_vanishing_of_degree_test u (fun y hy => hy.2) fun A a => hx A (by omega)⟩)
      (hp _ _ (fun _ => And.left) h_lt_1165) s0 hS fun _ => And.right
    by_cases un : IsUnit R
    · exact .aeval_zero_of_universal_vanishing fun x hx => (un.map (zero_free_polydisc_iff_ring_bifiltration u x)).ne_zero (hR x hx)
    rcases irreducible_or_factor un with ir | ⟨a, b, ha, hb, rfl⟩
    · by_cases d0 : pderiv none R = 0
      · obtain ⟨q, rfl⟩ := exists_embedding_transcendental_image d0
        exact (h0 Z int_109 h_lt_1165 ⟨q, fun z => tendsto_inv_pow_at_top_zero (by rw [z, map_zero]), hR⟩).mono (by omega)
      have d1 := aev_100 none R
      have d2 := localized_indicator_weight_sub_eq tendsto_inv_pow_at_top_zero un
      have matrix_reduction_of_auxiliary_bounds : OrthogonalParitySystem e (IsSymplecticLatticeComparison {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0}) := by
        have := he Z _ (fun i => X (.inl i)) (int_109.mono (by omega)) ((finrank_adjoin_le_card_of_galois_labels _ (total_degree_gen_le_two u (fun i => X (.inl i)) (fun j => X (.inr j))
          (fun _ => (totalDegree_X _).le) fun _ => (totalDegree_X _).le) (pderiv none R)).trans (by omega)) fun _ => (totalDegree_X _).le.trans (by omega)
        simp only [ev, map_gen, eval_X, Sum.elim_inl, Sum.elim_inr, exists_and_right, ← and_assoc, exists_eq_right', Ne, ← not_forall, ← translate_eq_zero_iff_eval_gen] at this
        exact fun x hx => this x fun A a b => hx A a fun y hy => hy A b
      have le : IsSymplecticLatticeComparison {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0} ⊆ Z := fun x hx => int_109 x fun A _ b => hx A fun y hy => b y hy.1
      have g : PairedRepresentationBounds (constantZero_1 + vector_submodule_of_matrix + differential_field_condition_11 + e + 1) (IsSymplecticLatticeComparison {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0}) := by
        by_cases d : linear_transform_condition u {x ∈ Z | zero_free_polydisc_iff_ring_bifiltration u x (pderiv none R) ≠ 0}
        · exact (h2 _ matrix_reduction_of_auxiliary_bounds (hp _ _ le h_lt_1165) (d.imp fun q hq => ⟨hq.1, fun x hx => translated_vanishing_of_degree_test u hq.2 fun A _ => hx A⟩)).mono (by omega)
        · obtain ⟨⟨x, hx⟩, ite_101⟩ := minimal_relation_of_independent_eval u ir.prime (fun x hx => ⟨hR x hx.1, hx.2⟩) d
          refine ⟨{_}, by rw [Set.encard_singleton]; exact Nat.one_le_cast.2 (by omega), Set.sUnion_singleton _, ?_⟩
          rintro _ rfl
          exact ⟨⟨⟨x, fun A a => a x hx⟩, fun A B h => (ite_101 A B fun y hy => h y fun A a => a y hy).imp (fun a y hy => hy A a) fun a y hy => hy B a⟩,
            matrix_reduction_of_auxiliary_bounds.mono (by omega)⟩
      convert g.homogeneous_ideal_linear_specialization (sub _ d0 (by omega)) using 1
      exact Set.Subset.antisymm (fun x hx => (em' _).imp (fun h A a => a x ⟨hx, h⟩) fun h => ⟨hx, h⟩) (Set.union_subset le fun _ => And.left)
    · have a0 := left_ne_zero_of_mul tendsto_inv_pow_at_top_zero
      have exi_122 := right_ne_zero_of_mul tendsto_inv_pow_at_top_zero
      have d1 := localized_indicator_weight_sub_eq a0 ha
      have d2 := localized_indicator_weight_sub_eq exi_122 hb
      rw [totalDegree_mul_of_isDomain a0 exi_122] at hc
      convert ((sub a a0 (by omega)).homogeneous_ideal_linear_specialization (sub b exi_122 (by omega))).mono (show _ ≤ constantZero_1 + vector_submodule_of_matrix + differential_field_condition_11 + e + 1 + vector_submodule_of_matrix by omega) using 1
      exact Set.Subset.antisymm (fun x hx => (mul_eq_zero.1 ((map_mul _ a b).symm.trans (hR x hx))).imp (And.intro hx) (And.intro hx))
        (Set.union_subset (fun _ => And.left) fun _ => And.left)

theorem paired_bounds_of_iterate_le (n : ℕ) : ∀ δ, ∃ B, ∀ Z : Set (ι → k), OrthogonalParitySystem δ Z → {u | ¬ linear_transform_condition u Z}.ncard < n → PairedRepresentationBounds B Z := by
  induction n with
  | zero => exact fun _ => ⟨0, fun _ _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ n ih =>
    intro δ
    obtain ⟨e, he⟩ := prime_degree_bounds_map_cast_int_matrix (k := k) (ι := ι) (σ := ι ⊕ ι) (κ := Option (ι ⊕ ι)) exists_uniform_lattice_bound_1 (δ + 2)
    choose B hB using fun u : Finset ι => paired_bounds_of_parity_reduction u exists_uniform_lattice_bound_1 (fun Z : Set (ι → k) => ({v | ¬ linear_transform_condition v Z} \ {u}).ncard < n)
      (fun Z W l h => lt_of_le_of_lt (Set.ncard_le_ncard (Set.sdiff_subset_sdiff_left fun v (wed_100 : ¬ linear_transform_condition v W) (d : linear_transform_condition v Z) =>
        wed_100 (d.imp fun _ a => ⟨a.1, fun x hx => a.2 x (l hx)⟩))) h)
      (fun δ => (ih δ).imp fun B h Z a b d => h Z a (lt_of_le_of_lt (Set.ncard_le_ncard (Set.subset_sdiff_singleton Set.Subset.rfl fun z => z d)) b)) (e + 1) δ
    refine ⟨∑ u, B u, fun Z int_109 hn => ?_⟩
    by_cases d : linear_transform_condition ∅ Z
    · obtain ⟨c, c0, hc⟩ := d
      refine .aeval_zero_of_universal_vanishing fun x hx => c0 (Eq.trans ?_ (hc x hx))
      rw [zero_free_polydisc_iff_ring_bifiltration, aeval_rename]
      refine (aeval_X_left_apply c).symm.trans (congrArg (aeval · c) (funext ?_))
      rintro (j | j) <;> simp [gen]
    obtain ⟨u, hu, homogeneous_relation_matrix⟩ := Set.exists_max_image {u | ¬ linear_transform_condition u Z} Finset.card (Set.toFinite _) ⟨∅, d⟩
    obtain ⟨R, tendsto_inv_pow_at_top_zero, hR⟩ := rel u fun i hi => by_contra fun a => Nat.not_succ_le_self _ ((Finset.card_insert_of_notMem hi).ge.trans (homogeneous_relation_matrix _ a))
    obtain ⟨z, hz⟩ : ∃ z, eval z R ≠ 0 := by_contra fun a => tendsto_inv_pow_at_top_zero (MvPolynomial.funext fun z => (not_not.1 (not_exists.1 a z)).trans (map_zero _).symm)
    have := he Z 1 (gen u (fun i => X (.inl i)) fun j => X (.inr j)) (int_109.mono (by omega)) (by simp) (fun o => (total_degree_gen_le_two u _ _
      (fun _ => (totalDegree_X _).le) (fun _ => (totalDegree_X _).le) o).trans (Nat.le_add_left 2 δ)) z
    simp only [map_gen, eval_X, Sum.elim_inl, Sum.elim_inr] at this
    by_contra g
    refine hz (this (fun A a b => by_contra fun a0 => g ((hB u Z A int_109 ?_ (fun z => a0 (by rw [z, map_zero])) (Nat.lt_succ_of_le a) fun x hx =>
      (translate_eq_zero_iff_eval_gen u x A).2 fun s => b _ ⟨x, hx, s, by simp, rfl⟩).mono (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ u)))) R ?_)
    · exact (Set.ncard_sdiff_singleton_lt_of_mem hu).trans_le (Nat.le_of_lt_succ hn)
    · rintro _ ⟨x, hx, s, -, rfl⟩
      exact (translate_eq_zero_iff_eval_gen u x R).1 (hR x hx) s

theorem comp (δ : ℕ) : ∃ B, ∀ Z : Set (ι → k), OrthogonalParitySystem δ Z → PairedRepresentationBounds B Z :=
  (paired_bounds_of_iterate_le exists_uniform_lattice_bound_1 ((Set.univ : Set (Finset ι)).ncard + 1) δ).imp fun _ h Z a => h Z a (Nat.lt_succ_of_le (Set.ncard_le_ncard (Set.subset_univ _)))

end UniformBounds_1.UniformPolynomialBounds
