import P.BoundedLatticePairsOfMem_M26573

noncomputable section
namespace w_arith.BaseValGeom
open w_arith.PolyValuations Classical
namespace prime_valuation_condition_holds_2

theorem regular_derivation_reconstruction {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
    {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} (A : PolynomialReconstructionConditions l D)
    (_hF : RegularDerivation D) (base : Set F) (T : A.I × PadicAlgCl p → Set F) (hb : base.Finite)
    (hT : ∀ s, (T s).Finite) (j : A.I) : Nonempty (FinitePadicDifferentialData A base T j) :=
  nonempty_finite_differential_data A base T hb hT j

section PoleBoundData
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F] [Algebra (PadicAlgCl p) F]
  {l : PadicAlgCl p → PadicAlgCl p} {D : Derivation (PadicAlgCl p) F F} {A : PolynomialReconstructionConditions l D}
  {base : Set F} {T : A.I × PadicAlgCl p → Set F} {J : Set A.I}

abbrev padic_differential_family (P : ∀ j : J, FinitePadicDifferentialData A base T j) : Type := A.V ⊕ Σ j : J, (P j).V

def combined_directional_data (P : ∀ j : J, FinitePadicDifferentialData A base T j) : padic_differential_family P → DirectionalValuationData p (PadicAlgCl p) F D
  | Sum.inl x => A.S x
  | Sum.inr y => (P y.1).S y.2

abbrev extend_local_section_2 (P : ∀ j : J, FinitePadicDifferentialData A base T j) : Type := Σ v : padic_differential_family P, (combined_directional_data P v).Dir

def analytic_estimate_of_homogeneous_cone (P : ∀ j : J, FinitePadicDifferentialData A base T j) (e : Σ x, (A.S x).Dir) : extend_local_section_2 P := ⟨Sum.inl e.1, e.2⟩

def exists_map_of_aeval_eq_zero_iff (P : ∀ j : J, FinitePadicDifferentialData A base T j) (j : J) (e : Σ y, ((P j).S y).Dir) : extend_local_section_2 P :=
  ⟨Sum.inr ⟨j, e.1⟩, e.2⟩

def section_source_map (P : ∀ j : J, FinitePadicDifferentialData A base T j) : extend_local_section_2 P → A.I × PadicAlgCl p
  | ⟨Sum.inl x, d⟩ => ((A.is_term_eval_section ⟨x, d⟩).1, 0)
  | ⟨Sum.inr y, d⟩ => (P y.1).src ⟨y.2, d⟩

def local_section_relation_1 (P : ∀ j : J, FinitePadicDifferentialData A base T j) (e e' : extend_local_section_2 P) : Prop :=
  (∃ j a b, (P j).Edge a b ∧ e = exists_map_of_aeval_eq_zero_iff P j a ∧ e' = exists_map_of_aeval_eq_zero_iff P j b) ∨
  ∃ j x b, A.is_term_eval_section x = (j.1, b) ∧ ((e = analytic_estimate_of_homogeneous_cone P x ∧ e' = exists_map_of_aeval_eq_zero_iff P j ((P j).port b)) ∨
    (e = exists_map_of_aeval_eq_zero_iff P j ((P j).port b) ∧ e' = analytic_estimate_of_homogeneous_cone P x))

def differential_family_core (P : ∀ j : J, FinitePadicDifferentialData A base T j) : padic_differential_family P → Prop
  | Sum.inl _ => True
  | Sum.inr y => (P y.1).core y.2

def differential_family_choice (P : ∀ j : J, FinitePadicDifferentialData A base T j) : ∀ v : padic_differential_family P, Bool → (combined_directional_data P v).Dir
  | Sum.inl x, b => (A.two x).choose b
  | Sum.inr y, b => (P y.1).mul_eq_map_inv_of_inv_eq y.2 b

def exists_extension_annihilator_le (P : ∀ j : J, FinitePadicDifferentialData A base T j) : ∀ v : padic_differential_family P, (combined_directional_data P v).Dir
  | Sum.inl x => (A.two x).choose true
  | Sum.inr y => (P y.1).up y.2

def differential_family_height (P : ∀ j : J, FinitePadicDifferentialData A base T j) (N : ℕ) : padic_differential_family P → ℕ
  | Sum.inl _ => N
  | Sum.inr y => (P y.1).height y.2

theorem flat_bound_of_surjective_tests (P : ∀ j : J, FinitePadicDifferentialData A base T j) (blo_104 : J.Finite)
    (h_mem_2089 : ∀ e : Σ x, (A.S x).Dir, A.InvariantOrthogonalityConditions ((A.is_term_eval_section e).1, 0) ((A.S e.1).w e.2) ∧
      A.drop ((A.is_term_eval_section e).1, 0) ((A.S e.1).w e.2) ≤ if A.c (A.is_term_eval_section e).1 = 0 then 1 else 0)
    (hres : ∀ e : Σ x, (A.S x).Dir, A.c (A.is_term_eval_section e).1 ≠ 0 → BasedComparisonFamily (A.S e.1) e.2)
    (hme_109 : ∀ e : Σ x, (A.S x).Dir, (A.is_term_eval_section e).1 ∉ J →
      A.valuation_condition_at_pair base ((A.is_term_eval_section e).1, 0) ((A.S e.1).w e.2))
    (h_loc_15940 : ∀ j, A.c j ≠ 0 → j ∈ J)
    (h_mem_44 : ∀ j a, GeneratedFunctionAlgebra (A.c j) a → (∃ g ∈ base, sum_109 ((A.H j).u a g) ≠ 0) → j ∈ J)
    (house_zero_2 : ∀ g h, D (g / h) ≠ 0 → ∃ i a, GeneratedFunctionAlgebra (A.c i) a ∧ 0 < sum_109 ((A.H i).u a (g / h)) ∧
      (sum_109 ((A.H i).u a g) ≠ 0 ∨ sum_109 ((A.H i).u a h) ≠ 0)) :
    Nonempty (RootedDirectionSystem A base T) := by
  classical
  have := A.finite
  have : Finite J := blo_104.to_subtype
  have : ∀ j : J, Finite (P j).V := fun j => (P j).finite
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ y : Σ j : J, (P j).V, (P y.1).height y.2 < N := by
    obtain ⟨M, hM⟩ := (Set.finite_range fun y : Σ j : J, (P j).V => (P y.1).height y.2).bddAbove
    exact ⟨M + 1, fun y => Nat.lt_succ_of_le (hM ⟨y, rfl⟩)⟩
  have hsym : ∀ e e', local_section_relation_1 P e e' → local_section_relation_1 P e' e := by
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact Or.inl ⟨j, b, a, (P j).symm a b h, rfl, rfl⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inr ⟨rfl, rfl⟩⟩
    · exact Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩
  let R : padic_differential_family P → padic_differential_family P → Prop := fun y z => ∃ d d', local_section_relation_1 P ⟨y, d⟩ ⟨z, d'⟩
  have h_loc_2401 : ∀ y z, R y z → R z y := fun y z ⟨d, d', h⟩ => ⟨d', d, hsym _ _ h⟩
  have hRT : ∀ y z, Relation.ReflTransGen R y z → Relation.ReflTransGen R z y := by
    intro y z h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih => exact (Relation.ReflTransGen.single (h_loc_2401 _ _ hbc)).trans ih
  have h_loc_8839 : ∀ (j : J) (y z : (P j).V),
      Relation.ReflTransGen R (Sum.inr ⟨j, y⟩) (Sum.inr ⟨j, z⟩) := by
    intro j y z
    have hl : ∀ y', Relation.ReflTransGen R (Sum.inr ⟨j, ((P j).port true).1⟩) (Sum.inr ⟨j, y'⟩) := by
      intro y'
      exact Relation.ReflTransGen.lift (fun v => (Sum.inr ⟨j, v⟩ : padic_differential_family P))
        (fun a b ⟨d, d', h⟩ => ⟨d, d', Or.inl ⟨j, ⟨a, d⟩, ⟨b, d'⟩, h, rfl, rfl⟩⟩) _ _ ((P j).conn y')
    exact (hRT _ _ (hl y)).trans (hl z)
  have h_loc_18975 : ∀ (x : Σ x, (A.S x).Dir) (j : J) (b : Bool), A.is_term_eval_section x = (j.1, b) →
      R (Sum.inl x.1) (Sum.inr ⟨j, ((P j).port b).1⟩) :=
    fun x j b hx => ⟨x.2, ((P j).port b).2, Or.inr ⟨j, x, b, hx, Or.inl ⟨rfl, rfl⟩⟩⟩
  have h_loc_7497 : ∀ e : Σ x, (A.S x).Dir, A.c (A.is_term_eval_section e).1 = 0 → (A.is_term_eval_section e).2 = true := by
    intro e he
    by_contra eva_108
    exact (A.germ e).1.1 (by simpa using eva_108) he
  have h_loc_7077 : ∀ x, Relation.ReflTransGen R (Sum.inl A.root) (Sum.inl x) := by
    intro x
    refine Relation.ReflTransGen.lift' (fun v => (Sum.inl v : padic_differential_family P)) ?_ _ _ (A.conn x)
    rintro y y' ⟨d, d', h_diff_20⟩
    by_cases hi : (A.is_term_eval_section ⟨y, d⟩).1 ∈ J
    · have h1 := h_loc_18975 ⟨y, d⟩ ⟨_, hi⟩ (A.is_term_eval_section ⟨y, d⟩).2 rfl
      have h2 := h_loc_18975 ⟨y', d'⟩ ⟨_, hi⟩ (A.is_term_eval_section ⟨y', d'⟩).2 (Prod.ext h_diff_20.symm rfl)
      exact (Relation.ReflTransGen.single h1).trans
        ((h_loc_8839 _ _ _).trans (Relation.ReflTransGen.single (h_loc_2401 _ _ h2)))
    · have hc : A.c (A.is_term_eval_section ⟨y, d⟩).1 = 0 := by
        by_contra h
        exact hi (h_loc_15940 _ h)
      have hc' : A.c (A.is_term_eval_section ⟨y', d'⟩).1 = 0 := by rw [← h_diff_20]; exact hc
      have he : A.is_term_eval_section ⟨y, d⟩ = A.is_term_eval_section ⟨y', d'⟩ := Prod.ext h_diff_20 (by rw [h_loc_7497 _ hc, h_loc_7497 _ hc'])
      have hy : y = y' := congrArg Sigma.fst (A.inj he)
      subst hy
      exact Relation.ReflTransGen.refl
  have hconn : ∀ v : padic_differential_family P, Relation.ReflTransGen R (Sum.inl A.root) v := by
    rintro (x | ⟨j, y⟩)
    · exact h_loc_7077 x
    · obtain ⟨e, he⟩ := A.exists_theta_mem_mul_with_smul_identity j.1 true (fun h => by cases h)
      exact (h_loc_7077 e.1).trans ((Relation.ReflTransGen.single (h_loc_18975 e j true he)).trans (h_loc_8839 _ _ _))
  refine ⟨{
    V := padic_differential_family P
    finite := inferInstance
    root := Sum.inl A.root
    S := combined_directional_data P
    src := section_source_map P
    difference_eq_sum_self_pairings := ?difference_eq_sum_self_pairings
    Edge := local_section_relation_1 P
    symm := hsym
    kinds := ?kinds
    edge := ?edge
    conn := hconn
    core := differential_family_core P
    up := exists_extension_annihilator_le P
    mul_eq_map_inv_of_inv_eq := differential_family_choice P
    height := differential_family_height P N
    side := ?side
    finite_step_measure := ?finite_step_measure
    full := ?full
    marks := ?marks }⟩
  case difference_eq_sum_self_pairings =>
    rintro ⟨x | y, d⟩
    · exact ⟨(h_mem_2089 ⟨x, d⟩).1, (A.germ ⟨x, d⟩).2,
        (h_mem_2089 ⟨x, d⟩).2.trans (by split_ifs <;> norm_num)⟩
    · exact (P y.1).difference_eq_sum_self_pairings ⟨y.2, d⟩
  case kinds =>
    rintro ⟨x | ⟨j, y⟩, d⟩
    · by_cases hi : (A.is_term_eval_section ⟨x, d⟩).1 ∈ J
      · exact Or.inl ⟨exists_map_of_aeval_eq_zero_iff P ⟨_, hi⟩ ((P ⟨_, hi⟩).port (A.is_term_eval_section ⟨x, d⟩).2),
          Or.inr ⟨⟨_, hi⟩, ⟨x, d⟩, (A.is_term_eval_section ⟨x, d⟩).2, rfl, Or.inl ⟨rfl, rfl⟩⟩⟩
      · exact Or.inr (Or.inl (hme_109 ⟨x, d⟩ hi))
    · rcases (P j).kinds ⟨y, d⟩ with ⟨e', lie_bracket_eq_zero_of_ne⟩ | ⟨b, hb, he⟩ | hf | hE
      · exact Or.inl ⟨exists_map_of_aeval_eq_zero_iff P j e', Or.inl ⟨j, ⟨y, d⟩, e', lie_bracket_eq_zero_of_ne, rfl, rfl⟩⟩
      · obtain ⟨e, hae⟩ := A.exists_theta_mem_mul_with_smul_identity j.1 b hb
        refine Or.inl ⟨analytic_estimate_of_homogeneous_cone P e, Or.inr ⟨j, e, b, hae, Or.inr ⟨?_, rfl⟩⟩⟩
        show exists_map_of_aeval_eq_zero_iff P j ⟨y, d⟩ = exists_map_of_aeval_eq_zero_iff P j ((P j).port b)
        rw [he]
      · exact Or.inr (Or.inl hf)
      · exact Or.inr (Or.inr hE)
  case edge =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).edge a b h
    · have hs : section_source_map P (analytic_estimate_of_homogeneous_cone P x) = (j.1, 0) := by
        show ((A.is_term_eval_section x).1, 0) = _
        rw [hx]
      have hs' : section_source_map P (exists_map_of_aeval_eq_zero_iff P j ((P j).port b)) = (j.1, 0) := (P j).prime_finset_condition b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs.trans hs'.symm, ?_⟩
      rw [hs]
      exact (P j).link b hg.1 _ hg
    · have hs : section_source_map P (analytic_estimate_of_homogeneous_cone P x) = (j.1, 0) := by
        show ((A.is_term_eval_section x).1, 0) = _
        rw [hx]
      have hs' : section_source_map P (exists_map_of_aeval_eq_zero_iff P j ((P j).port b)) = (j.1, 0) := (P j).prime_finset_condition b
      have hg := (A.germ x).1
      rw [hx] at hg
      refine ⟨hs'.trans hs.symm, ?_⟩
      rw [hs']
      exact scaled_filtration_compatibility_symm ((P j).link b hg.1 _ hg)
  case side =>
    rintro e e' (⟨j, a, b, h, rfl, rfl⟩ | ⟨j, x, b, hx, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩)
    · exact (P j).side a b h
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).prime_set_eq b hg.1 with ⟨hnc, height_linear_forms_le⟩ | ⟨hc, co_mul_vec_eq_map_of_real_mul_vec, -, -, -⟩
      · exact Or.inl ⟨hnc, height_linear_forms_le, hN ⟨j, ((P j).port b).1⟩⟩
      · have hc' : A.c (A.is_term_eval_section x).1 ≠ 0 := by rw [hx]; exact hc
        have hd := (h_mem_2089 x).2
        simp only [hc', ↓reduceIte] at hd
        exact Or.inr (Or.inr ⟨trivial, co_mul_vec_eq_map_of_real_mul_vec, hres x hc', hd, (A.two x.1).choose_spec x.2 hc'⟩)
    · have hg := (A.germ x).1
      rw [hx] at hg
      rcases (P j).prime_set_eq b hg.1 with ⟨hnc, height_linear_forms_le⟩ | ⟨-, co_mul_vec_eq_map_of_real_mul_vec, hr, hd, ht⟩
      · exact Or.inr (Or.inl ⟨hnc, height_linear_forms_le⟩)
      · have hs' : section_source_map P (exists_map_of_aeval_eq_zero_iff P j ((P j).port b)) = (j.1, 0) := (P j).prime_finset_condition b
        refine Or.inr (Or.inr ⟨co_mul_vec_eq_map_of_real_mul_vec, trivial, hr, ?_, ht⟩)
        rw [hs']
        exact hd
  case finite_step_measure =>
    rintro (x | ⟨j, y⟩) hx
    · exact absurd trivial hx
    · exact (P j).finite_step_measure y hx
  case full =>
    intro g hg h hh hD
    obtain ⟨i, a, ha, hpos, exists_linear_derivation_matrix⟩ := house_zero_2 g h hD
    have hi : i ∈ J := h_mem_44 i a ha (exists_linear_derivation_matrix.elim (fun h1 => ⟨g, hg, h1⟩) (fun h1 => ⟨h, hh, h1⟩))
    obtain ⟨x, d, hlt⟩ := (P ⟨i, hi⟩).full g hg h hh a ha hpos
    exact ⟨Sum.inr ⟨⟨i, hi⟩, x⟩, d, hlt⟩
  case marks =>
    intro i a ha hz
    have hi := h_mem_44 i a ha hz
    obtain ⟨e, hs, hE⟩ := (P ⟨i, hi⟩).marks a ha hz
    exact ⟨exists_map_of_aeval_eq_zero_iff P ⟨i, hi⟩ e, hs, hE⟩

end PoleBoundData

theorem prime_valuation_condition_8 : rooted_direction_system_existence := by
  intro p _ F _ _ D l A hF base T hb hT
  classical
  let J : Set A.I := {j | A.c j ≠ 0 ∨ ∃ a, GeneratedFunctionAlgebra (A.c j) a ∧ ∃ g ∈ base, sum_109 ((A.H j).u a g) ≠ 0}
  have hP : ∀ j : J, Nonempty (FinitePadicDifferentialData A base T j) := fun j => regular_derivation_reconstruction A hF base T hb hT j
  refine flat_bound_of_surjective_tests (J := J) (fun j => Classical.choice (hP j)) (finite_active_reconstruction_indices A base hb)
    (fun e => reconstruction_germ_bound A _ _ _ (A.germ e).1) (fun e hc => reconstruction_of_coeff_ne_zero A e hc) ?_
    (fun j h => Or.inl h) (fun j a ha hz => Or.inr ⟨a, ha, hz⟩) (fun g h hD => exists_index_of_deriv_div_ne_zero A hF g h hD)
  intro e he
  have hc : A.c (A.is_term_eval_section e).1 = 0 := by
    by_contra h
    exact he (Or.inl h)
  have hz : ∀ a, GeneratedFunctionAlgebra (A.c (A.is_term_eval_section e).1) a → ∀ g ∈ base, sum_109 ((A.H (A.is_term_eval_section e).1).u a g) = 0 := by
    intro a ha g hg
    by_contra h
    exact he (Or.inr ⟨a, ha, g, hg, h⟩)
  have hg := (A.germ e).1
  have hb' : (A.is_term_eval_section e).2 = true := by
    by_contra eva_108
    exact hg.1 (by simpa using eva_108) hc
  rw [hb'] at hg
  exact reconstruction_of_zero_coefficient A base _ hc hz _ hg

end prime_valuation_condition_holds_2

theorem prime_valuation_condition_holds_2 : rooted_direction_system_existence := by
  exact prime_valuation_condition_holds_2.prime_valuation_condition_8

end w_arith.BaseValGeom
