import Mathlib

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.estimate_le_of_index_le
open Polynomial Set
section
variable {A : Type} [CommRing A] [Inv A] {S S' : Set A} {i j k d e : ℕ} {a b : A} {f g : A[X]}
def is_algebraic_of_mem_adjoin_1 : ℕ → Set A → Set A
  | 0, S => insert 0 (insert 1 S)
  | k + 1, S => is_algebraic_of_mem_adjoin_1 k S ∪ image2 (· + ·) (is_algebraic_of_mem_adjoin_1 k S) (is_algebraic_of_mem_adjoin_1 k S) ∪ image2 (· * ·) (is_algebraic_of_mem_adjoin_1 k S) (is_algebraic_of_mem_adjoin_1 k S) ∪ (- ·) '' is_algebraic_of_mem_adjoin_1 k S ∪ (·⁻¹) '' is_algebraic_of_mem_adjoin_1 k S
theorem up (h : a ∈ is_algebraic_of_mem_adjoin_1 j S) (l : j ≤ k := by omega) : a ∈ is_algebraic_of_mem_adjoin_1 k S := by
  induction l with
  | refl => exact h
  | step _ h => exact .inl (.inl (.inl (.inl h)))
theorem annihilate_creation_prod_of_vanish : 0 ∈ is_algebraic_of_mem_adjoin_1 k S := up (j := 0) (.inl rfl)
theorem box_divisibility_of_separation : 1 ∈ is_algebraic_of_mem_adjoin_1 k S := up (j := 0) (.inr (.inl rfl))
theorem exists_valuation_adapted_coordinates (h : a ∈ S) : a ∈ is_algebraic_of_mem_adjoin_1 k S := up (j := 0) (.inr (.inr h))
theorem add (p : a ∈ is_algebraic_of_mem_adjoin_1 k S) (q : b ∈ is_algebraic_of_mem_adjoin_1 k S) : a + b ∈ is_algebraic_of_mem_adjoin_1 (k + 1) S := .inl (.inl (.inl (.inr ⟨a, p, b, q, rfl⟩)))
theorem mul (p : a ∈ is_algebraic_of_mem_adjoin_1 k S) (q : b ∈ is_algebraic_of_mem_adjoin_1 k S) : a * b ∈ is_algebraic_of_mem_adjoin_1 (k + 1) S := .inl (.inl (.inr ⟨a, p, b, q, rfl⟩))
theorem exi_106 (p : a ∈ is_algebraic_of_mem_adjoin_1 k S) : -a ∈ is_algebraic_of_mem_adjoin_1 (k + 1) S := .inl (.inr ⟨a, p, rfl⟩)
theorem exi_104 (p : a ∈ is_algebraic_of_mem_adjoin_1 k S) : a⁻¹ ∈ is_algebraic_of_mem_adjoin_1 (k + 1) S := .inr ⟨a, p, rfl⟩
theorem fg_adjoin_and_is_transcendence_basis (p : a ∈ is_algebraic_of_mem_adjoin_1 k S) (q : b ∈ is_algebraic_of_mem_adjoin_1 k S) : a - b ∈ is_algebraic_of_mem_adjoin_1 (k + 2) S := sub_eq_add_neg a b ▸ add (up p) (exi_106 q)
theorem quadratic_form_sub_le (h : S ⊆ is_algebraic_of_mem_adjoin_1 j S') : is_algebraic_of_mem_adjoin_1 k S ⊆ is_algebraic_of_mem_adjoin_1 (j + k) S' := by
  induction k with
  | zero => rintro _ (rfl | rfl | a); exacts [annihilate_creation_prod_of_vanish, box_divisibility_of_separation, h a]
  | succ k t =>
    rintro _ ((((a | ⟨_, p, _, q, rfl⟩) | ⟨_, p, _, q, rfl⟩) | ⟨_, p, rfl⟩) | ⟨_, p, rfl⟩)
    exacts [up (t a), add (t p) (t q), mul (t p) (t q), exi_106 (t p), exi_104 (t p)]
theorem subspace_divisor_of_le (h : S ⊆ S') : is_algebraic_of_mem_adjoin_1 k S ⊆ is_algebraic_of_mem_adjoin_1 k S' := fun _ a => up (quadratic_form_sub_le (j := 0) (fun _ b => exists_valuation_adapted_coordinates (h b)) a)
theorem finite_subspace_divisor_data (h : S.Finite) : (is_algebraic_of_mem_adjoin_1 k S).Finite := by
  induction k with
  | zero => exact (h.insert _).insert _
  | succ k t => exact (((t.union (t.image2 _ t)).union (t.image2 _ t)).union (t.image _)).union (t.image _)
theorem pol_100 {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ is_algebraic_of_mem_adjoin_1 k S) : ∑ i ∈ s, x i ∈ is_algebraic_of_mem_adjoin_1 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact annihilate_creation_prod_of_vanish
  | cons i s n t =>
    rw [Finset.sum_cons, Finset.card_cons]
    exact add (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem witt_filtration_finset_prod {ι : Type} {s : Finset ι} {x : ι → A} (h : ∀ i ∈ s, x i ∈ is_algebraic_of_mem_adjoin_1 k S) : ∏ i ∈ s, x i ∈ is_algebraic_of_mem_adjoin_1 (k + s.card) S := by
  induction s using Finset.cons_induction with
  | empty => exact box_divisibility_of_separation
  | cons i s n t =>
    rw [Finset.prod_cons, Finset.card_cons]
    exact mul (k := k + s.card) (up (h i (by simp))) (t fun i m => h i (by simp [m]))
theorem pow (h : a ∈ is_algebraic_of_mem_adjoin_1 k S) (n : ℕ) : a ^ n ∈ is_algebraic_of_mem_adjoin_1 (k + n) S := by simpa using witt_filtration_finset_prod (s := .range n) fun _ _ => h
theorem linear_differential_operator_identity (n : ℕ) : (n : A) ∈ is_algebraic_of_mem_adjoin_1 n S := by simpa using pol_100 (k := 0) (S := S) (s := .range n) fun _ _ => box_divisibility_of_separation
omit [Inv A] in
def is_polynomial_map (d : ℕ) (S : Set A) : Set A[X] := {f | f.natDegree ≤ d ∧ ∀ i, f.coeff i ∈ S}
omit [Inv A] in
theorem is_polynomial_map.mono (h : f ∈ is_polynomial_map d S) (s : S ⊆ S') (l : d ≤ e := by omega) : f ∈ is_polynomial_map e S' := ⟨h.1.trans l, fun i => s (h.2 i)⟩
omit [Inv A] in
theorem is_polynomial_map.fin (h : S.Finite) : (is_polynomial_map d S).Finite := Finite.of_injOn (f := fun (f : A[X]) (i : Fin (d + 1)) => f.coeff i)
  (t := {g | ∀ i, g i ∈ S}) (fun _ a i => a.2 i.1) (fun _ a _ b e => (ext_iff_natDegree_le a.1 b.1).2 fun i l => congrFun e ⟨i, Nat.lt_succ_of_le l⟩)
  (Finite.pi' fun _ : Fin (d + 1) => h)
namespace is_polynomial_map
theorem up (h : f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 j S)) (l : d ≤ e := by omega) (l' : j ≤ k := by omega) : f ∈ is_polynomial_map e (is_algebraic_of_mem_adjoin_1 k S) := mono h (fun _ a => estimate_le_of_index_le.up a l') l
theorem compare_compatible_matrix_images (h : a ∈ is_algebraic_of_mem_adjoin_1 k S) (l : i ≤ d := by omega) : monomial i a ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S) :=
  ⟨(natDegree_monomial_le a).trans l, fun j => by rw [coeff_monomial]; split_ifs; exacts [h, annihilate_creation_prod_of_vanish]⟩
theorem C (h : a ∈ is_algebraic_of_mem_adjoin_1 k S) : C a ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S) := compare_compatible_matrix_images h
theorem exists_bounded_local_ideal_expansion : (0 : A[X]) ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S) := ⟨Nat.zero_le _, fun _ => annihilate_creation_prod_of_vanish⟩
theorem X (l : 1 ≤ d := by omega) : X ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S) := compare_compatible_matrix_images box_divisibility_of_separation
variable (p : f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S))
include p
theorem add (q : g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S)) : f + g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 1) S) :=
  ⟨natDegree_add_le_of_degree_le p.1 q.1, fun i => coeff_add f g i ▸ estimate_le_of_index_le.add (p.2 i) (q.2 i)⟩
theorem exi_106 : -f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 1) S) := ⟨(natDegree_neg f).trans_le p.1, fun i => coeff_neg f i ▸ estimate_le_of_index_le.exi_106 (p.2 i)⟩
theorem fg_adjoin_and_is_transcendence_basis (q : g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S)) : f - g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 2) S) := sub_eq_add_neg f g ▸ add (up p) (exi_106 q)
theorem smooth_mollifier_commutator_deriv_bound (h : a ∈ is_algebraic_of_mem_adjoin_1 k S) : Polynomial.C a * f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 1) S) :=
  ⟨(natDegree_C_mul_le a f).trans p.1, fun i => coeff_C_mul f ▸ estimate_le_of_index_le.mul h (p.2 i)⟩
theorem mul (q : g ∈ is_polynomial_map e (is_algebraic_of_mem_adjoin_1 k S)) : f * g ∈ is_polynomial_map (d + e) (is_algebraic_of_mem_adjoin_1 (k + (d + e) + 2) S) := ⟨natDegree_mul_le_of_le p.1 q.1, fun i => by
  obtain l | l := le_or_gt i (d + e)
  · rw [coeff_mul]; exact estimate_le_of_index_le.up (pol_100 fun x _ => estimate_le_of_index_le.mul (p.2 _) (q.2 _)) (by simp; omega)
  · rw [coeff_eq_zero_of_natDegree_lt ((natDegree_mul_le_of_le p.1 q.1).trans_lt l)]; exact annihilate_creation_prod_of_vanish⟩
theorem aev_100 : derivative f ∈ is_polynomial_map (d - 1) (is_algebraic_of_mem_adjoin_1 (k + d + 1) S) := ⟨(natDegree_derivative_le f).trans (Nat.sub_le_sub_right p.1 1), fun i => by
  rw [coeff_derivative, ← Nat.cast_succ]
  obtain l | l := le_or_gt (i + 1) d
  · exact estimate_le_of_index_le.mul (estimate_le_of_index_le.up (p.2 _)) (estimate_le_of_index_le.up (linear_differential_operator_identity _))
  · rw [coeff_eq_zero_of_natDegree_lt (p.1.trans_lt l), zero_mul]; exact annihilate_creation_prod_of_vanish⟩
theorem ev (h : a ∈ is_algebraic_of_mem_adjoin_1 k S) : f.eval a ∈ is_algebraic_of_mem_adjoin_1 (k + 2 * d + 2) S := by
  rw [eval_eq_sum_range' (Nat.lt_succ_of_le p.1)]
  exact estimate_le_of_index_le.up (pol_100 (k := k + d + 1) fun i m => estimate_le_of_index_le.mul (estimate_le_of_index_le.up (p.2 i)) (estimate_le_of_index_le.up (pow h i) (by simp at m; omega))) (by simp; omega)
theorem polynomial_expression_bound_map_of_monomials (q : g ∈ is_polynomial_map 1 (is_algebraic_of_mem_adjoin_1 k S)) : f.comp g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + d * (d + 3)) S) := by
  induction d generalizing f with
  | zero => rw [eq_C_of_natDegree_le_zero p.1, C_comp]; exact C (p.2 0)
  | succ d t =>
    rw [← f.divX_mul_X_add, add_comp, mul_comp, X_comp, C_comp]
    exact up (add (mul (t ⟨by rw [natDegree_divX_eq_natDegree_tsub_one]; have := p.1; omega, fun i => by rw [coeff_divX]; exact p.2 _⟩) (up q))
      (C (estimate_le_of_index_le.up (p.2 0)))) le_rfl (by ring_nf; omega)
omit p in
theorem hol_100 [Nontrivial A] (m : g.Monic) (n : ℕ) : ∀ k f, g ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S) → f ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 k S) → f.degree < n →
    ∃ q ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 4 * n) S), ∃ r ∈ is_polynomial_map d (is_algebraic_of_mem_adjoin_1 (k + 4 * n) S), f = g * q + r ∧ r.degree < g.degree := by
  induction n with
  | zero => exact fun k f _ p l => ⟨0, exists_bounded_local_ideal_expansion, f, p, by simp, l.trans_le (zero_le_degree_iff.2 m.ne_zero)⟩
  | succ n t =>
    intro k f a p l
    obtain c | c := lt_or_ge f.degree g.degree
    · exact ⟨0, exists_bounded_local_ideal_expansion, f, up p, by simp, c⟩
    have o : f ≠ 0 := fun o => m.ne_zero (degree_eq_bot.1 (le_bot_iff.1 (by simpa only [o, degree_zero] using c)))
    have u := div_wf_lemma ⟨c, o⟩ m
    obtain ⟨q, b, r, b', e, l'⟩ := t (k + 3) _ (up a) ⟨(natDegree_le_natDegree u.le).trans p.1, fun i => by
      rw [coeff_sub, mul_left_comm, coeff_C_mul, coeff_mul_X_pow']
      exact estimate_le_of_index_le.fg_adjoin_and_is_transcendence_basis (estimate_le_of_index_le.up (p.2 i)) (estimate_le_of_index_le.mul (p.2 _) (by split_ifs; exacts [a.2 _, annihilate_creation_prod_of_vanish]))⟩
      (u.trans_le (Order.le_of_lt_succ (by exact_mod_cast l)))
    exact ⟨_, up (add b (compare_compatible_matrix_images (estimate_le_of_index_le.up (p.2 f.natDegree)) ((Nat.sub_le _ g.natDegree).trans p.1))), r, up b', by
      rw [← C_mul_X_pow_eq_monomial, coeff_natDegree]; linear_combination e, l'⟩
end is_polynomial_map
end
section
variable {K K' : Type} [Field K] [Field K'] {S S' : Set (K × K')} {k d : ℕ} {f : (K × K')[X]}
def Z (S : Set (K × K')) : Prop := ∀ u ∈ S, u.1 = 0 ↔ u.2 = 0
theorem Z.exi_104 (h : Z S) {u} (m : u ∈ S) (o : u ≠ 0) : u⁻¹ * u = 1 :=
  Prod.ext (inv_mul_cancel₀ fun e => o (Prod.ext e ((h u m).1 e))) (inv_mul_cancel₀ fun e => o (Prod.ext ((h u m).2 e) e))
theorem Z.monic_of_monic_specializations (h : Z S) (p : f ∈ is_polynomial_map d S) (o : f ≠ 0) : (C f.leadingCoeff⁻¹ * f).Monic :=
  monic_C_mul_of_mul_leadingCoeff_eq_one (h.exi_104 (p.2 _) (leadingCoeff_ne_zero.2 o))
theorem height_aeval_le (b : K × K') : (f.eval b).1 = (f.map (.fst K K')).eval b.1 := by
  simpa using (eval₂_hom (p := f) (.fst K K') b).symm.trans (eval_map _ _).symm
theorem exists_partial_specialization_lift (b : K × K') : (f.eval b).2 = (f.map (.snd K K')).eval b.2 := by
  simpa using (eval₂_hom (p := f) (.snd K K') b).symm.trans (eval_map _ _).symm
structure RingOperationFiltration {A : Type} [CommRing A] (G : ℕ → Set A) : Prop where
  one : 0 ∈ G 0 ∧ 1 ∈ G 0
  st : ∀ k, ∀ a ∈ G k, a ∈ G (k + 1) ∧ -a ∈ G (k + 1) ∧ ∀ b ∈ G k, a + b ∈ G (k + 1) ∧ a * b ∈ G (k + 1)
theorem RingOperationFiltration.up {A : Type} [CommRing A] {G : ℕ → Set A} (g : RingOperationFiltration G) : Monotone G := monotone_nat_of_le_succ fun k a m => (g.st k a m).1
theorem exists_valuation_extension_adjoin {G : ℕ → Set (K × K')} (g : RingOperationFiltration G) (s : S ⊆ G 0) (z : Z (G (2 * k))) :
    ∀ u ∈ is_algebraic_of_mem_adjoin_1 k S, ∃ p ∈ G (2 * k), ∃ q ∈ G (2 * k), IsUnit q ∧ u * q = p := by
  induction k with
  | zero => exact fun u m => ⟨u, by rcases m with rfl | rfl | m; exacts [g.one.1, g.one.2, s m], 1, g.one.2, isUnit_one, mul_one u⟩
  | succ k t =>
    have mem_subfield_of_algebraic_sequence : G (2 * k) ⊆ G (2 * (k + 1)) := g.up (by omega)
    have m : ∀ {a b}, a ∈ G (2 * k) → b ∈ G (2 * k) → a * b ∈ G (2 * k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
    replace t := t fun u a => z u (mem_subfield_of_algebraic_sequence a)
    rintro _ ((((a | ⟨x, a, y, b, rfl⟩) | ⟨x, a, y, b, rfl⟩) | ⟨x, a, rfl⟩) | ⟨x, a, rfl⟩) <;> obtain ⟨p, a1, q, a2, a3, le_one_sub_inv_mul⟩ := t _ a
    · exact ⟨p, mem_subfield_of_algebraic_sequence a1, q, mem_subfield_of_algebraic_sequence a2, a3, le_one_sub_inv_mul⟩
    · obtain ⟨p', evr_100, q', blm_100, def_100, par_102⟩ := t _ b
      exact ⟨_, ((g.st _ _ (m a1 blm_100)).2.2 _ (m evr_100 a2)).1, _, (g.st _ _ (m a2 blm_100)).1, a3.mul def_100, by rw [← le_one_sub_inv_mul, ← par_102]; ring⟩
    · obtain ⟨p', evr_100, q', blm_100, def_100, par_102⟩ := t _ b
      exact ⟨_, (g.st _ _ (m a1 evr_100)).1, _, (g.st _ _ (m a2 blm_100)).1, a3.mul def_100, by rw [← le_one_sub_inv_mul, ← par_102]; ring⟩
    · exact ⟨_, (g.st _ _ (g.st _ _ a1).2.1).1, q, mem_subfield_of_algebraic_sequence a2, a3, by rw [← le_one_sub_inv_mul]; ring⟩
    obtain rfl | o := eq_or_ne p 0
    · exact ⟨0, mem_subfield_of_algebraic_sequence a1, q, mem_subfield_of_algebraic_sequence a2, a3, by rw [a3.mul_left_eq_zero.1 le_one_sub_inv_mul]; ext <;> simp⟩
    have := IsUnit.of_mul_eq_one_right _ (z.exi_104 (mem_subfield_of_algebraic_sequence a1) o)
    refine ⟨q, mem_subfield_of_algebraic_sequence a2, p, mem_subfield_of_algebraic_sequence a1, this, ?_⟩
    obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (isUnit_of_mul_isUnit_left (le_one_sub_inv_mul ▸ this))
    rw [← le_one_sub_inv_mul]; ext <;> simp [c.ne_zero, c'.ne_zero]
structure CanonicalAnticommutationRelations (r : K → K → Prop) : Prop where
  zero : ∀ x, x = 0 ↔ r x 0 ∧ r 0 x
  sc : ∀ x y z, z ≠ 0 → (r (x * z ^ 2) (y * z ^ 2) ↔ r x y)
variable (r : K → K → Prop) (r' : K' → K' → Prop)
def AffineRelationSystem (S : Set (K × K')) : Prop := ∀ u ∈ S, ∀ v ∈ S, r u.1 v.1 ↔ r' u.2 v.2
def Core : Prop := ∀ d S, S.Finite → AffineRelationSystem r r' (is_algebraic_of_mem_adjoin_1 (ack 4 (ack 4 d)) S) → ∀ b, ∃ b', AffineRelationSystem r r' (eval (b, b') '' is_polynomial_map d (is_algebraic_of_mem_adjoin_1 0 S))
variable {r r'}
omit [Field K] [Field K'] in
theorem AffineRelationSystem.mono (h : AffineRelationSystem r r' S') (s : S ⊆ S') : AffineRelationSystem r r' S := fun u a v b => h u (s a) v (s b)
variable (ρ : CanonicalAnticommutationRelations r) (ρ' : CanonicalAnticommutationRelations r')
include ρ ρ'
theorem AffineRelationSystem.z (h : AffineRelationSystem r r' S) (o : 0 ∈ S) : Z S := fun u a => by rw [ρ.zero, ρ'.zero]; exact (h u a 0 o).and (h 0 o u a)
theorem AffineRelationSystem.exists_valuation_extension_adjoin {G : ℕ → Set (K × K')} (g : RingOperationFiltration G) (s : S ⊆ G 0) (h : AffineRelationSystem r r' (G (2 * k + 2))) : AffineRelationSystem r r' (is_algebraic_of_mem_adjoin_1 k S) := fun u a v b => by
  have t := estimate_le_of_index_le.exists_valuation_extension_adjoin g s ((h.mono (g.up (Nat.le_add_right _ 2))).z ρ ρ' (g.up (Nat.zero_le _) g.one.1))
  obtain ⟨⟨_, a1, q, a2, a3, rfl⟩, _, evr_100, q', blm_100, def_100, rfl⟩ := And.intro (t u a) (t v b)
  have m : ∀ {k a b}, a ∈ G k → b ∈ G k → a * b ∈ G (k + 1) := fun p q => ((g.st _ _ p).2.2 _ q).2
  have := h _ (m (m a1 a2) (m blm_100 blm_100)) _ (m (m evr_100 blm_100) (m a2 a2))
  obtain ⟨c, c'⟩ := Prod.isUnit_iff.1 (a3.mul def_100)
  rw [show u * q * q * (q' * q') = u * (q * q') ^ 2 by ring, show v * q' * q' * (q * q) = v * (q * q') ^ 2 by ring] at this
  exact (ρ.sc _ _ _ c.ne_zero).symm.trans (this.trans (ρ'.sc _ _ _ c'.ne_zero))
theorem AffineRelationSystem.section_of_specialization {β : K × K'} (h : AffineRelationSystem r r' (eval β '' is_polynomial_map (2 ^ (2 * k + 2)) (is_algebraic_of_mem_adjoin_1 (8 ^ (2 * k + 2)) S))) : AffineRelationSystem r r' (is_algebraic_of_mem_adjoin_1 k (insert β S)) := by
  refine AffineRelationSystem.exists_valuation_extension_adjoin ρ ρ' (G := fun j => eval β '' is_polynomial_map (2 ^ j) (is_algebraic_of_mem_adjoin_1 (8 ^ j) S)) ⟨⟨⟨_, is_polynomial_map.C annihilate_creation_prod_of_vanish, eval_C⟩, _, is_polynomial_map.C box_divisibility_of_separation, eval_C⟩, ?_⟩ ?_ h
  · rintro j _ ⟨f, p, rfl⟩
    have := Nat.pow_le_pow_left (show 2 ≤ 8 by omega) j
    have := Nat.two_pow_pos j
    exact ⟨⟨f, is_polynomial_map.up p, rfl⟩, ⟨_, is_polynomial_map.up (is_polynomial_map.exi_106 p), eval_neg _ _⟩, by
      rintro _ ⟨g, q, rfl⟩; exact ⟨⟨_, is_polynomial_map.up (is_polynomial_map.add p q), eval_add⟩, _, is_polynomial_map.up (is_polynomial_map.mul p q), eval_mul⟩⟩
  · rintro _ (rfl | a); exacts [⟨_, is_polynomial_map.X, eval_X⟩, ⟨_, is_polynomial_map.C (exists_valuation_adapted_coordinates a), eval_C⟩]
end
end PolynomialMethods.estimate_le_of_index_le
