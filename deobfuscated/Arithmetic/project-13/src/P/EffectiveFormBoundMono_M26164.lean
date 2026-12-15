import P.EtaleSolution_M04379

noncomputable section
namespace w_arith.RelativeForm_1
open MvPolynomial w_arith.V w_arith.V.EffectiveForm_1
open w_arith.V.EffectiveHeightBounds.exponential_integrability_inequality (subst)
open AbcStatement_1 (ht)
open Fintype (card)

private def mvp_100 {σ : Type} (P : MvPolynomial σ ℤ) : ℕ := ∑ a ∈ P.support, (P.coeff a).natAbs

private theorem absolute_size_eq_sum_of_support_subset_1 {σ : Type} (P : MvPolynomial σ ℤ) (s : Finset (σ →₀ ℕ))
    (h : P.support ⊆ s) :
    mvp_100 P = ∑ a ∈ s, (P.coeff a).natAbs :=
  Finset.sum_subset h fun a _ ha => by simp [notMem_support_iff.mp ha]

private theorem coe_107 {σ : Type} (P Q : MvPolynomial σ ℤ) : mvp_100 (P + Q) ≤
    mvp_100 P + mvp_100 Q := by
  classical
  rw [absolute_size_eq_sum_of_support_subset_1 (P + Q) _ support_add, absolute_size_eq_sum_of_support_subset_1 P (P.support ∪ Q.support)
    Finset.subset_union_left, absolute_size_eq_sum_of_support_subset_1 Q
        (P.support ∪ Q.support) Finset.subset_union_right,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by simpa using Int.natAbs_add_le (P.coeff a) (Q.coeff a)

private theorem sum_101 {σ ι : Type} (s : Finset ι) (f : ι → MvPolynomial σ ℤ) :
    mvp_100 (∑ i ∈ s, f i) ≤ ∑ i ∈ s, mvp_100 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mvp_100]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (coe_107 _ _).trans (Nat.add_le_add_left ih _)

private theorem sum_nat_abs_coeff_monomial_2 {σ : Type} (m : σ →₀ ℕ) (c : ℤ) : mvp_100 (monomial m c) =
    c.natAbs := by
  classical
  by_cases hc : c = 0
  · simp [hc, mvp_100]
  · simp [mvp_100, support_monomial, hc]

private theorem absolute_size_rename_le {σ τ : Type} (e : σ → τ) (P : MvPolynomial σ ℤ) :
    mvp_100 (rename e P) ≤ mvp_100 P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_101 _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  rw [rename_monomial, sum_nat_abs_coeff_monomial_2]

private theorem total_degree_pderiv_le_of_le_succ {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    (pderiv i P).totalDegree ≤ P.totalDegree := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun a ha => ?_)
  rw [pderiv_monomial]
  refine (totalDegree_monomial_le _ _).trans (le_trans ?_ (le_totalDegree ha))
  exact Finset.sum_le_sum_of_subset_of_nonneg Finsupp.support_tsub
      (fun _ _ _ => Nat.zero_le _) |>.trans'
    (Finset.sum_le_sum fun j _ => by simp)

private theorem absolute_size_pderiv_le {σ : Type} (P : MvPolynomial σ ℤ) (i : σ) :
    mvp_100 (pderiv i P) ≤ P.totalDegree * mvp_100 P := by
  classical
  conv_lhs => rw [P.as_sum]
  rw [map_sum]
  refine (sum_101 _ _).trans ?_
  rw [mvp_100, Finset.mul_sum]
  refine Finset.sum_le_sum fun a ha => ?_
  rw [pderiv_monomial, sum_nat_abs_coeff_monomial_2, Int.natAbs_mul, Int.natAbs_natCast, mul_comm]
  exact Nat.mul_le_mul_right _ ((monomial_le_degreeOf i ha).trans (degreeOf_le_totalDegree P i))

private theorem effective_form_bound_mono {σ : Type} {b b' : ℕ} {P : MvPolynomial σ ℤ} (h : b ≤ b')
    (hP : Bounded_1 b P) :
    Bounded_1 b' P :=
  ⟨hP.1.trans h, hP.2.trans (Nat.pow_le_pow_right (by norm_num) h)⟩

private theorem bounded_rename_of_le {σ τ : Type} {b : ℕ} (e : σ → τ) {P : MvPolynomial σ ℤ}
    (h : Bounded_1 b P) :
    Bounded_1 b (rename e P) :=
  ⟨(totalDegree_rename_le e P).trans h.1, (absolute_size_rename_le e P).trans h.2⟩

private theorem iterated_pderiv_degree_and_bound {σ : Type} {b D : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 b P)
    (hD : P.totalDegree ≤ D) (ℓ : List σ) :
    (ℓ.foldr (fun i Q => pderiv i Q) P).totalDegree ≤ D ∧
      Bounded_1 (b + ℓ.length * D) (ℓ.foldr (fun i Q => pderiv i Q) P) := by
  induction ℓ with
  | nil => exact ⟨hD, by simpa using hP⟩
  | cons i ℓ ih =>
    obtain ⟨h1, h2, h3⟩ := ih
    simp only [List.foldr_cons, List.length_cons]
    refine ⟨(total_degree_pderiv_le_of_le_succ _ i).trans h1, (total_degree_pderiv_le_of_le_succ _ i).trans (h2.trans ?_),
      (absolute_size_pderiv_le _ i).trans ?_⟩
    · exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (Nat.le_succ _)) _
    · calc _ ≤ 2 ^ D * 2 ^ (b + ℓ.length * D) := Nat.mul_le_mul (h1.trans Nat.lt_two_pow_self.le) h3
        _ = 2 ^ (b + (ℓ.length + 1) * D) := by rw [← pow_add]; congr 1; ring

private def place_degree_bound {s g : ℕ} (E : Fin s → Fin (g + 1)) : Fin s →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (E i : ℕ)

private def indexed_monomial_polynomial_1 (γ : Type) {σ : Type} {s : ℕ} (e : Fin s → σ) (g : ℕ) :
    MvPolynomial ((γ ⊕ (Fin s → Fin (g + 1))) ⊕ σ) ℤ :=
  ∑ E, X (Sum.inl (Sum.inr E)) * rename (Sum.inr ∘ e) (monomial (place_degree_bound E) 1)

private theorem sum_monomials_eq_self {K : Type} [CommRing K] {s g : ℕ} (P : MvPolynomial (Fin s) K)
    (hP : P.totalDegree ≤ g) : ∑ E : Fin s → Fin (g + 1),
        monomial (place_degree_bound E) (P.coeff (place_degree_bound E)) = P := by
  classical
  have hinj : Function.Injective (place_degree_bound (s := s) (g := g)) := fun E E' h =>
    funext fun i => Fin.ext (by simpa [place_degree_bound] using DFunLike.congr_fun h i)
  rw [← Finset.sum_image (f := fun d => monomial d (P.coeff d)) fun E _ E' _ h => hinj h]
  conv_rhs => rw [P.as_sum]
  refine (Finset.sum_subset (fun d hd => ?_) fun d _ hd => ?_).symm
  · have hd' : ∀ i, d i < g + 1 := fun i =>
      Nat.lt_succ_of_le ((Finsupp.le_degree i d).trans ((le_totalDegree hd).trans hP))
    exact Finset.mem_image.2 ⟨fun i => ⟨d i, hd' i⟩, Finset.mem_univ _, by ext i; simp [place_degree_bound]⟩
  · simp [notMem_support_iff.1 hd]

private theorem subst_indexed_monomial {K γ σ : Type} [CommRing K] {s g : ℕ} (c : γ → K)
    (e : Fin s → σ)
    (P : MvPolynomial (Fin s) K) (hP : P.totalDegree ≤ g) :
    subst (Sum.elim c fun E => P.coeff (place_degree_bound E)) (indexed_monomial_polynomial_1 γ e g) = rename e P := by
  conv_rhs => rw [← sum_monomials_eq_self P hP]
  simp only [subst, indexed_monomial_polynomial_1, map_sum, map_mul, aeval_X, aeval_rename, Sum.elim_inl,
      Sum.elim_inr]
  refine Finset.sum_congr rfl fun E _ => ?_
  simp [monomial_eq, Function.comp_def]

private theorem total_degree_indexed_monomial_le {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    (indexed_monomial_polynomial_1 γ e g).totalDegree ≤ s * g + 1 := by
  refine totalDegree_finsetSum_le fun E _ => (totalDegree_mul _ _).trans ?_
  rw [totalDegree_X, add_comm]
  refine Nat.add_le_add_right ((totalDegree_rename_le _ _).trans
      ((totalDegree_monomial_le _ _).trans ?_)) 1
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  calc ∑ i, id (place_degree_bound E i) ≤ ∑ _i : Fin s, g :=
        Finset.sum_le_sum fun i _ => by simpa [place_degree_bound] using Nat.lt_succ_iff.1 (E i).2
    _ = s * g := by simp

private theorem bounded_of_degree_bounds {γ σ : Type} {s g : ℕ} (e : Fin s → σ) :
    Bounded_1 ((g + 1) ^ s + (s * g + 1)) (indexed_monomial_polynomial_1 γ e g) := by
  refine ⟨(total_degree_indexed_monomial_le e).trans (Nat.le_add_left _ _), ?_⟩
  have h : mvp_100 (indexed_monomial_polynomial_1 γ e g) ≤ (g + 1) ^ s :=
    calc _ ≤ ∑ h_arg_14822 : Fin s → Fin (g + 1), 1 :=
          (sum_101 _ _).trans (Finset.sum_le_sum fun E _ => by
            rw [rename_monomial, X, monomial_mul_monomial, one_mul, sum_nat_abs_coeff_monomial_2]; simp)
      _ = (g + 1) ^ s := by simp
  exact h.trans ((Nat.lt_two_pow_self).le.trans
      (Nat.pow_le_pow_right two_pos (Nat.le_add_right _ _)))

private theorem subst_pderiv_inr {α β F : Type} [CommRing F] (c : α → F) (i : β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (pderiv (Sum.inr i) P) = pderiv i (subst c P) := by
  classical
  simp only [subst]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p v hp =>
    rcases v with a | b
    · simp [hp]
    · by_cases hb : b = i
      · subst hb; simp [hp]
      · simp [hp, hb]

private theorem subst_iterated_pderiv_inr {α β F : Type} [CommRing F] (c : α → F) (ℓ : List β)
    (P : MvPolynomial (α ⊕ β) ℤ) :
    subst c (ℓ.foldr (fun i Q => pderiv (Sum.inr i) Q) P) =
        ℓ.foldr (fun i Q => pderiv i Q) (subst c P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons]; rw [subst_pderiv_inr, ih]

private theorem rename_iterated_pderiv {α β R : Type} [CommRing R] {f : α → β}
    (hf : Function.Injective f)
    (ℓ : List α) (P : MvPolynomial α R) :
    rename f (ℓ.foldr (fun i Q => pderiv i Q) P) =
        (ℓ.map f).foldr (fun i Q => pderiv i Q) (rename f P) := by
  induction ℓ with
  | nil => rfl
  | cons i ℓ ih => simp only [List.foldr_cons, List.map_cons]; rw [← ih, pderiv_rename hf]

private theorem subst_rename_inl {γ δ ι F : Type} [CommRing F] (c : γ → F) (d : δ → F)
    (P : MvPolynomial (γ ⊕ ι) ℤ) : subst (Sum.elim c d) (rename (Sum.map Sum.inl id) P) =
        subst c P := by
  simp only [subst, aeval_rename]
  congr 2
  funext k
  rcases k with k | k <;> rfl

private theorem degree_cost_le_iterate {g s d : ℕ} (hs : 1 ≤ s) (module_condition_of_valuation_and_aut : s ≤ d) :
    g + (g + 1) ^ s ≤ (g + 2) ^ (d + 3) ∧ (g + 1) ^ s + (s * g + 1) * (g + 1) ≤
        (g + 2) ^ (d + 3) := by
  set m := g + 2 with hm
  have par_101 : 2 ≤ m := by omega
  have hM : m ^ (d + 3) = m ^ (d + 2) * m := pow_succ _ _
  have h1 : (g + 1) ^ s ≤ m ^ (d + 2) :=
    (Nat.pow_le_pow_left (by omega) s).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have eval2_smul_of_is_homogeneous : s ≤ m ^ s := Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left par_101 s)
  have h2 : (s * g + 1) * (g + 1) ≤ m ^ (d + 2) :=
    calc (s * g + 1) * (g + 1) ≤ (s * m) * m := Nat.mul_le_mul (by nlinarith) (by omega)
      _ ≤ (m ^ s * m) * m := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ eval2_smul_of_is_homogeneous)
      _ = m ^ (s + 2) := by ring
      _ ≤ m ^ (d + 2) := Nat.pow_le_pow_right (by omega) (by omega)
  have h3 : g ≤ m ^ (d + 2) := (by omega : g ≤ m).trans (Nat.le_self_pow (by omega) m)
  have h4 : 2 * m ^ (d + 2) ≤ m ^ (d + 3) := by rw [hM, mul_comm]; exact Nat.mul_le_mul_left _ par_101
  constructor <;> omega

private theorem ht_nonneg_5 {k : Type} [Field k] [NumberField k] (x : k) : 0 ≤ ht x :=
  div_nonneg (Height.zero_le_logHeight₁ _) (Nat.cast_nonneg _)

theorem effective_coset_condition_holds : effective_coset_condition_4 := by
  intro cut k _ _ d g 𝓛 c a h hS h_arg_6004 lattice_period_condition_holds
  classical
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_arg_9240, h_loc_9833⟩ := lattice_period_condition_holds
  set T := Finset.univ.map 𝓛.e with hT
  let toT : Fin 𝓛.s → T := fun i => ⟨𝓛.e i, Finset.mem_map_of_mem _ (Finset.mem_univ i)⟩
  have h_inj_38 : Function.Injective toT := fun i i' hii => 𝓛.e.injective (congrArg Subtype.val hii)
  obtain ⟨ℓ, j, hℓ, h_loc_11894⟩ := cut (Fin d) k k T (fun i => subst c (𝓛.R i)) a (rename toT H) h_arg_6004
    (by
      rw [Algebra.algebraMap_self, map_id]
      exact fun h' => h_ne_zero_173 (rename_injective _ h_inj_38 (by rw [h', map_zero])))
    (by rw [aeval_rename]; rw [← coe_aeval_eq_eval] at h_loc_9833; exact h_loc_9833)
  obtain ⟨j₀, -, degree_budget⟩ := Finset.mem_map.1 j.2
  rw [← degree_budget] at h_loc_11894
  have hlen : ℓ.length ≤ g := hℓ.trans ((totalDegree_rename_le _ _).trans h_loc_10253)
  have hs1 : 1 ≤ 𝓛.s := Fin.pos j₀
  have module_condition_of_valuation_and_aut : 𝓛.s ≤ d := by
    have := Fintype.card_le_of_embedding 𝓛.e
    rwa [Fintype.card_fin, Fintype.card_fin] at this
  obtain ⟨h_loc_11426, h_loc_14887⟩ := degree_cost_le_iterate (g := g) hs1 module_condition_of_valuation_and_aut
  set J := (Finset.univ : Finset (Fin 𝓛.s)).erase j₀
  let index : Fin J.card → Fin 𝓛.s := fun m => (J.equivFin.symm m : Fin 𝓛.s)
  have h_inj_35 : Function.Injective index :=
      fun m m' hm => J.equivFin.symm.injective (Subtype.ext hm)
  have eva_108 : ∀ m, index m ≠ j₀ := fun m => (Finset.mem_erase.1 (J.equivFin.symm m).2).1
  have hcover : ∀ m, m ≠ j₀ → ∃ m', index m' = m := fun m hm =>
    ⟨J.equivFin ⟨m, Finset.mem_erase.2 ⟨hm, Finset.mem_univ m⟩⟩, by simp [index]⟩
  let c' : 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1)) → k := Sum.elim c fun E => H.coeff (place_degree_bound E)
  let D := (ℓ.map Subtype.val).foldr (fun i P => pderiv (Sum.inr i) P) (indexed_monomial_polynomial_1 𝓛.γ 𝓛.e g)
  let h_loc_4366 : V.CoprimeSumHypotheses.PointedFieldExtension (Fin d) 0 :=
    { γ := 𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))
      c := fun _ => 0
      s := J.card
      e := ⟨fun m => 𝓛.e (index m), 𝓛.e.injective.comp h_inj_35⟩
      R := Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
      ρ := fun i => i.elim0 }
  have is_unit_of_matrix_base_change : Finset.univ.map h_loc_4366.e = T.erase (𝓛.e j₀) := by
    ext y
    simp only [hT, Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro ⟨m, rfl⟩
      exact ⟨fun h' => eva_108 m (𝓛.e.injective h'), index m, rfl⟩
    · rintro ⟨hy, m, rfl⟩
      obtain ⟨m', hm'⟩ := hcover m fun h' => hy (h' ▸ rfl)
      exact ⟨m', show 𝓛.e (index m') = 𝓛.e m by rw [hm']⟩
  have hR : (fun i => subst c' (h_loc_4366.R i)) = Function.update (fun i => subst c (𝓛.R i)) (𝓛.e j₀)
      (rename Subtype.val (List.foldr (fun i P => pderiv i P) (rename toT H) ℓ)) := by
    funext i
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D
          (𝓛.e j₀)) = _
      rw [Function.update_self, subst_iterated_pderiv_inr, subst_indexed_monomial c 𝓛.e H h_loc_10253,
        rename_iterated_pderiv Subtype.val_injective, rename_rename]
      rfl
    · rw [Function.update_of_ne hi]
      show subst c' (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i))
          (𝓛.e j₀) D i) = _
      rw [Function.update_of_ne hi, subst_rename_inl]
  have h_loc_11860 : coordinate_polynomial_relations h_loc_4366 c' a := by
    show polynomial_coordinate_family_condition (Finset.univ.map h_loc_4366.e) (fun i => subst c' (h_loc_4366.R i)) a
    rw [is_unit_of_matrix_base_change, hR]
    exact h_loc_11894
  have h0 : 0 ≤ h := (ht_nonneg_5 _).trans (h_arg_9240 0)
  refine ⟨h_loc_4366, c', ⟨?_, fun i => ?_, fun i => i.elim0⟩, h_loc_11860, ?_, ?_⟩
  · show card (𝓛.γ ⊕ (Fin 𝓛.s → Fin (g + 1))) ≤ _
    rw [Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]
    exact (Nat.add_le_add_right hS.1 _).trans h_loc_11426
  · show Bounded_1 _ (Function.update (fun i => rename (Sum.map Sum.inl id) (𝓛.R i)) (𝓛.e j₀) D i)
    rcases eq_or_ne i (𝓛.e j₀) with rfl | hi
    · rw [Function.update_self]
      have hD := (iterated_pderiv_degree_and_bound (bounded_of_degree_bounds (γ := 𝓛.γ) (g := g) 𝓛.e)
        (total_degree_indexed_monomial_le 𝓛.e) ((ℓ.map Subtype.val).map Sum.inr)).2
      rw [List.foldr_map] at hD
      refine effective_form_bound_mono ?_ hD
      simp only [List.length_map]
      have : (𝓛.s * g + 1) + ℓ.length * (𝓛.s * g + 1) ≤ (𝓛.s * g + 1) * (g + 1) :=
        calc _ = (𝓛.s * g + 1) * (ℓ.length + 1) := by ring
          _ ≤ _ := Nat.mul_le_mul_left _ (by omega)
      omega
    · rw [Function.update_of_ne hi]
      exact effective_form_bound_mono ((by omega : g ≤ g + (g + 1) ^ 𝓛.s).trans h_loc_11426)
          (bounded_rename_of_le _ (hS.2.1 i))
  · show J.card + 1 = 𝓛.s
    rw [Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin]
    omega
  · rw [height_1, height_1, Fintype.sum_sum_type]
    simp only [c', Sum.elim_inl, Sum.elim_inr]
    have h1 : ∑ E : Fin 𝓛.s → Fin (g + 1), ht (H.coeff (place_degree_bound E)) ≤ ((g + 1 : ℝ)) ^ 𝓛.s * h := by
      refine (Finset.sum_le_sum fun E _ => h_arg_9240 _).trans ?_
      simp
    have h2 : ((g + 1 : ℝ)) ^ 𝓛.s * h ≤ ((g : ℝ) + 1) ^ d * h :=
      mul_le_mul_of_nonneg_right (pow_le_pow_right₀
          (by linarith [(Nat.cast_nonneg g : (0 : ℝ) ≤ g)]) module_condition_of_valuation_and_aut) h0
    linarith

end w_arith.RelativeForm_1
