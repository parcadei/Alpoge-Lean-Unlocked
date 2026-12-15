module
public import P.Sized_M66245

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Field
open MvPolynomial
open Fintype (card)

namespace absolute_value_lift_criterion

section CommonModulusApproximation_1

variable {σ τ : Type}

theorem effective_form_bound_mono {g g' : ℕ} (hg : g ≤ g') {P : MvPolynomial σ ℤ} (h : Bounded_1 g P) : Bounded_1 g' P :=
  ⟨h.1.trans hg, h.2.trans (Nat.pow_le_pow_right two_pos hg)⟩

theorem bounded_rename_of_le {g : ℕ} {f : σ → τ} (hf : Function.Injective f) {P : MvPolynomial σ ℤ}
    (h : Bounded_1 g P) : Bounded_1 g (rename f P) := by
  classical
  refine ⟨(totalDegree_rename_le f P).trans h.1, ?_⟩
  rw [support_rename_of_injective hf,
    Finset.sum_image fun a _ b _ hab => Finsupp.mapDomain_injective hf hab]
  simpa [coeff_rename_mapDomain f hf] using h.2

theorem alg_111 {K : Type} [CommRing K] {g g' : ℕ} (hg : g ≤ g') {y : τ → K} {x : K}
    (h : Alg_102 g y x) : Alg_102 g' y x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  exact ⟨H, hH, effective_form_bound_mono hg hb, hx⟩

theorem alg_of_size_comp_equiv {K : Type} [CommRing K] {g : ℕ} {y : τ → K} {x : K} (e : σ ≃ τ)
    (h : Alg_102 g y x) : Alg_102 g (y ∘ e) x := by
  obtain ⟨H, hH, hb, hx⟩ := h
  refine ⟨rename (Option.map e.symm) H, ?_, bounded_rename_of_le (Option.map_injective e.symm.injective) hb, ?_⟩
  · exact (rename_injective _ (Option.map_injective e.symm.injective)).ne_iff' (map_zero _) |>.mpr hH
  · have hcomp : (fun o : Option σ => o.elim x (y ∘ e)) ∘ Option.map e.symm = fun o => o.elim x y := by
      funext o
      cases o <;> simp
    rw [aeval_rename, hcomp]
    exact hx

theorem is_algebraic_adjoin_of_alg_of_size {K : Type} [Field K] [CharZero K] {g : ℕ} {y : τ → K} {x : K}
    (hy : AlgebraicIndependent ℚ y) (h : Alg_102 g y x) :
    IsAlgebraic (IntermediateField.adjoin ℚ (Set.range y)) x := by
  rw [IntermediateField.isAlgebraic_adjoin_iff]
  by_contra hx
  obtain ⟨H, hH, -, house_zero_2⟩ := h
  have hind := (hy.option_iff_transcendental x).mpr hx
  apply hH
  apply map_injective (algebraMap ℤ ℚ) (algebraMap ℤ ℚ).injective_int
  apply hind
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact house_zero_2

end CommonModulusApproximation_1

section PolynomialDegree_8

variable {σ τ R : Type} [CommRing R]

theorem pderiv_rename_of_injective {f : σ → τ} (hf : Function.Injective f) (k : σ) (p : MvPolynomial σ R) :
    pderiv (f k) (rename f p) = rename f (pderiv k p) := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp only [map_mul, rename_X, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply, hf.eq_iff]
    split_ifs <;> simp

theorem partial_rename_outside_range {f : σ → τ} {l : τ} (hl : ∀ k, f k ≠ l) (p : MvPolynomial σ R) :
    pderiv l (rename f p) = 0 := by
  classical
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    simp [Derivation.leibniz, hp, (hl i).symm]

theorem sum_mul_pderiv_rename {F : Type} [Field F] [Fintype σ] [Fintype τ] {f : σ → τ} (hf : Function.Injective f)
    (u z : τ → F) (P : MvPolynomial σ ℤ) :
    ∑ l, u l * aeval z (pderiv l (rename f P)) = ∑ k, u (f k) * aeval (z ∘ f) (pderiv k P) := by
  classical
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.image f)) fun l _ hl => ?_,
    Finset.sum_image fun a _ b _ hab => hf hab]
  · simp [pderiv_rename_of_injective hf, aeval_rename]
  · rw [partial_rename_outside_range fun k hk => hl (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, hk⟩), map_zero, mul_zero]

variable {γ F : Type} [Field F]

theorem aeval_sum_elim_constants (c : γ → F) (t : σ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) :
    aeval t (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) = aeval (Sum.elim c t) P := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => cases i <;> simp only [map_mul, aeval_X, hp, Sum.elim_inl, Sum.elim_inr, aeval_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem partial_specialize_right (c : γ → F) (P : MvPolynomial (γ ⊕ σ) ℤ) (l : σ) :
    pderiv l (aeval (Sum.elim (fun j => C (c j)) X) P : MvPolynomial σ F) =
      aeval (Sum.elim (fun j => C (c j)) X) (pderiv (.inr l) P) := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    cases i with
    | inl j => simp [Derivation.leibniz, hp]
    | inr s =>
      simp only [map_mul, aeval_X, Sum.elim_inr, Derivation.leibniz, pderiv_X, hp, smul_eq_mul, Pi.single_apply,
        Sum.inr.injEq, map_add]
      split_ifs <;> simp

end PolynomialDegree_8

section PairedFrameCondition

variable {σ : Type} (S : RationalShadowApproximation σ) (ν : Type)

def extend_sum_index_1 : S.γ ⊕ σ → S.γ ⊕ (σ ⊕ ν) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)

theorem sum_embedding_injective : Function.Injective (extend_sum_index_1 S ν) := by
  rintro (a | a) (b | b) h <;> simp_all [extend_sum_index_1]

theorem sum_elim_comp_embedding {K : Type} (c : S.γ → K) (x : σ ⊕ ν → K) :
    Sum.elim c x ∘ extend_sum_index_1 S ν = Sum.elim c (x ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

def extended_variable_support : Finset (S.γ ⊕ (σ ⊕ ν)) := S.U.disjSum (S.T.disjSum ∅)

variable {ν}

def combined_relation_family (ρ : ν → MvPolynomial (σ ⊕ ν) ℤ) : S.γ ⊕ (σ ⊕ ν) → MvPolynomial (S.γ ⊕ (σ ⊕ ν)) ℤ
  | .inl j => rename Sum.inl (S.H j)
  | .inr (.inl s) => rename (extend_sum_index_1 S ν) (S.R s)
  | .inr (.inr n) => rename Sum.inr (ρ n)

variable {S}

theorem bounded_extended_polynomial_system {g : ℕ} {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} (hρ : ∀ i, Bounded_1 g (ρ i)) (hS : S.Pol_100 g) :
    ∀ i, Bounded_1 g (combined_relation_family S ρ i)
  | .inl j => bounded_rename_of_le Sum.inl_injective (hS.2.1 j)
  | .inr (.inl s) => bounded_rename_of_le (sum_embedding_injective S ν) (hS.2.2 s)
  | .inr (.inr n) => bounded_rename_of_le Sum.inr_injective (hρ n)

theorem tangent_lift_of_etale_solution [Fintype σ] [DecidableEq σ] [Fintype ν] [DecidableEq ν] {F : Type} [Field F]
    {ρ : ν → MvPolynomial (σ ⊕ ν) ℤ} {c : S.γ → F} {x : σ ⊕ ν → F} {v : σ → σ ⊕ ν → F}
    (hx : Tangent_1 ρ x v) (hS : S.EtaleSolution c (x ∘ Sum.inl)) :
    polynomial_coordinate_family_condition (extended_variable_support S ν) (combined_relation_family S ρ) (Sum.elim c x) := by
  refine ⟨?_, fun u hu coefficient_linear_map_3 => ?_⟩
  · rintro (j | s | n) hi
    · simpa [combined_relation_family, aeval_rename] using hS.1.1 j (by simpa [extended_variable_support] using hi)
    · rw [combined_relation_family, aeval_rename, sum_elim_comp_embedding, ← aeval_sum_elim_constants]
      exact hS.2.1 s (by simpa [extended_variable_support] using hi)
    · simpa [combined_relation_family, aeval_rename] using hx.1 n
  have h1 : ∀ j, u (.inl j) = 0 := by
    have := hS.1.2 (u ∘ Sum.inl) (fun j hj => hu _ (by simp [extended_variable_support, hj])) fun j hj => by
      have h := coefficient_linear_map_3 (.inl j) (by simp [extended_variable_support, hj])
      rw [combined_relation_family, sum_mul_pderiv_rename Sum.inl_injective] at h
      simpa using h
    exact fun j => congrFun this j
  have h2 : ∀ s, u (.inr (.inl s)) = 0 := by
    have := hS.2.2 (fun s => u (.inr (.inl s))) (fun s hs => hu _ (by simp [extended_variable_support, hs])) fun s hs => by
      have h := coefficient_linear_map_3 (.inr (.inl s)) (by simp [extended_variable_support, hs])
      rw [combined_relation_family, sum_mul_pderiv_rename (sum_embedding_injective S ν), sum_elim_comp_embedding, Fintype.sum_sum_type] at h
      simpa [extend_sum_index_1, h1, partial_specialize_right, aeval_sum_elim_constants] using h
    exact fun s => congrFun this s
  have h3 : ∀ n, u (.inr (.inr n)) = 0 := by
    have := Matrix.eq_zero_of_mulVec_eq_zero hx.2.1 (v := fun n => u (.inr (.inr n))) (funext fun n => by
      have h := coefficient_linear_map_3 (.inr (.inr n)) (by simp [extended_variable_support])
      rw [combined_relation_family, sum_mul_pderiv_rename Sum.inr_injective, Fintype.sum_sum_type] at h
      simpa [Matrix.mulVec, dotProduct, h2, mul_comm] using h)
    exact fun n => congrFun this n
  funext i
  rcases i with j | s | n
  exacts [h1 j, h2 s, h3 n]

end PairedFrameCondition

section Bounds

variable {G G' : ℕ → ℕ}

theorem five_mul_le_window (hG : Num_100 G) (b : ℕ) : 5 * b ≤ G b := by
  refine le_trans ?_ (hG.2 b)
  calc 5 * b ≤ (b + 2) ^ 2 := by nlinarith [Nat.le_mul_self b]
    _ ≤ (b + 2) ^ (b + 2) := Nat.pow_le_pow_right (by omega) (by omega)

theorem maj_100 (hG : Num_100 G) {m n : ℕ} (h : m ≤ n) (b : ℕ) : G^[m] b ≤ G^[n] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact Function.id_le_iterate_of_id_le (fun b => (by omega : b ≤ 5 * b).trans (five_mul_le_window hG b)) k _

theorem five_mul_le_lift (h : Lift G G') (g : ℕ) : 5 * g ≤ G' g :=
  (five_mul_le_window h.1 g).trans ((maj_100 h.1 (by norm_num : 1 ≤ 99) g).trans (h.2 g))

theorem apply_double_le_lift (h : Lift G G') (g : ℕ) : G (2 * g) ≤ G' g := by
  have h2 : G (2 * g) ≤ G^[2] g :=
    h.1.1 ((by omega : 2 * g ≤ 5 * g).trans (five_mul_le_window h.1 g))
  exact h2.trans ((maj_100 h.1 (by norm_num : 2 ≤ 99) g).trans (h.2 g))

end Bounds

section DifferentialCoordinateSystem

variable {σ : Type} (S : RationalShadowApproximation σ) (ν : Type)

def sum_complement_equiv : S.U ⊕ S.T ≃ extended_variable_support S ν :=
  Equiv.ofBijective (Sum.elim (fun j => ⟨.inl j.1, by simp [extended_variable_support]⟩) fun s => ⟨.inr (.inl s.1), by simp [extended_variable_support]⟩)
    ⟨by rintro (⟨a, ha⟩ | ⟨a, ha⟩) (⟨b, hb⟩ | ⟨b, hb⟩) h <;> simp_all [Subtype.ext_iff], by
      rintro ⟨j | s | n, h⟩
      · exact ⟨.inl ⟨j, by simpa [extended_variable_support] using h⟩, rfl⟩
      · exact ⟨.inr ⟨s, by simpa [extended_variable_support] using h⟩, rfl⟩
      · simp [extended_variable_support] at h⟩

theorem sum_complement_equiv_apply {K : Type} (w : S.γ ⊕ (σ ⊕ ν) → K) :
    (fun t : extended_variable_support S ν => w t) ∘ sum_complement_equiv S ν = S.exists_embedding_transcendental_image (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) := by
  funext a
  cases a <;> rfl

end DifferentialCoordinateSystem

section Basis

variable {K α β γ ι : Type} [Field K] [CharZero K]

theorem algebraic_independence_exchange [Finite ι] (a : α → K) (b : β → K) (c : γ → K) (w : ι → K)
    (hind : AlgebraicIndependent ℚ (Sum.elim a b)) (ha : ∀ i, a i ∈ gen c)
    (hc : ∀ j, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range a)) (c j)) (hw : gen w = ⊤)
    (hK : ∀ l, IsAlgebraic (IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))) (w l)) :
    IsTranscendenceBasis (gen c) b := by
  set infinite_place_bounds_1 := IntermediateField.adjoin ℚ (Set.range a)
  have hswap : Sum.elim a b ∘ Sum.swap = Sum.elim b a := by
    funext z
    cases z <;> rfl
  have hb₀ : AlgebraicIndependent infinite_place_bounds_1 b := IntermediateField.algebraicIndependent_adjoin_iff.mpr
    (AlgebraicIndependent.sumElim_iff.mp (hswap ▸ hind.comp Sum.swap (Function.LeftInverse.injective Sum.swap_swap))).2
  have hle : infinite_place_bounds_1 ≤ gen c := IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨i, rfl⟩; exact ha i)
  let _ : Algebra infinite_place_bounds_1 (gen c) := (IntermediateField.inclusion hle).toRingHom.toAlgebra
  have : IsScalarTower infinite_place_bounds_1 (gen c) K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Algebra.IsAlgebraic infinite_place_bounds_1 (gen c) := ⟨fun z => by
    have nonvanishing_on_closed_ball_of_frequently : gen c ≤ (algebraicClosure infinite_place_bounds_1 K).restrictScalars ℚ :=
      IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨j, rfl⟩; exact mem_algebraicClosure_iff.mpr (hc j))
    exact (isAlgebraic_algHom_iff (IsScalarTower.toAlgHom infinite_place_bounds_1 (gen c) K) Subtype.val_injective).mp
      (mem_algebraicClosure_iff.mp (nonvanishing_on_closed_ball_of_frequently z.2))⟩
  have hb : AlgebraicIndependent (gen c) b := hb₀.extendScalars (gen c)
  refine hb.isTranscendenceBasis_iff_isAlgebraic.mpr (IntermediateField.isAlgebraic_adjoin_iff_top.mp ?_)
  set L := IntermediateField.adjoin (gen c) (Set.range b)
  set κ₁ := IntermediateField.adjoin ℚ (Set.range (Sum.elim a b))
  have hle₁ : κ₁ ≤ L.restrictScalars ℚ := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i | i, rfl⟩
    · show a i ∈ L
      exact L.algebraMap_mem ⟨a i, ha i⟩
    · show b i ∈ L
      exact IntermediateField.subset_adjoin (gen c) (Set.range b) (Set.mem_range_self i))
  let φ : κ₁ →+* L :=
    { toFun := fun z => ⟨z, hle₁ z.2⟩, map_one' := rfl, map_mul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl }
  let _ : Algebra κ₁ L := φ.toAlgebra
  have : IsScalarTower κ₁ L K := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have nonvanishing_on_closed_ball_of_frequently : gen w ≤ (algebraicClosure κ₁ K).restrictScalars ℚ :=
    IntermediateField.adjoin_le_iff.mpr (by rintro _ ⟨l, rfl⟩; exact mem_algebraicClosure_iff.mpr (hK l))
  refine ⟨fun z => ?_⟩
  have hz : IsAlgebraic κ₁ z := mem_algebraicClosure_iff.mp (nonvanishing_on_closed_ball_of_frequently (by rw [hw]; trivial))
  have hinj : Function.Injective (algebraMap κ₁ L) := fun x y h => Subtype.ext (congrArg Subtype.val h :)
  exact hz.extendScalars hinj

end Basis

end absolute_value_lift_criterion

open absolute_value_lift_criterion in
theorem absolute_value_lift_2 : absolute_value_lift_criterion := by
  intro dual lift etale G G' hGG' hL g σ ν F _ _ _ _ _ _ ρ S x v c hcard hρ h_loc_18029 htan hat
  classical
  have h_mem_1411 : Pol_100.IsIntegralPlanePresentation G := hL.2.2.2.2.2.2.2.2.2.1
  have h_loc_892 := tangent_lift_of_etale_solution htan hat
  obtain ⟨K, _, _, w, hgen, hspec, house_zero_2, hind⟩ :=
    lift (S.γ ⊕ (σ ⊕ ν)) F (extended_variable_support S ν) (combined_relation_family S ρ) (Sum.elim c x) h_loc_892
  have h_loc_234 : polynomial_coordinate_family_condition (extended_variable_support S ν) (combined_relation_family S ρ) w :=
    etale _ K F (extended_variable_support S ν) (combined_relation_family S ρ) w (Sum.elim c x) hspec house_zero_2 h_loc_892
  have hme_109 : AlgebraicIndependent ℚ (S.exists_embedding_transcendental_image (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) := by
    rw [← sum_complement_equiv_apply]
    exact hind.comp _ (sum_complement_equiv S ν).injective
  have h_le_2946 : card (S.γ ⊕ (σ ⊕ ν)) ≤ 2 * g := by
    rw [Fintype.card_sum]
    have := h_loc_18029.1
    omega
  have hsize : ∀ l, Alg_102 (G' g) (S.exists_embedding_transcendental_image (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl)) (w l) := fun l => by
    have h := h_mem_1411 (2 * g) _ K (extended_variable_support S ν) (combined_relation_family S ρ) w h_le_2946
      (fun i _ => effective_form_bound_mono (by omega) (bounded_extended_polynomial_system hρ h_loc_18029 i)) h_loc_234 l
    have h' := alg_of_size_comp_equiv (sum_complement_equiv S ν) h
    rw [sum_complement_equiv_apply] at h'
    exact alg_111 (apply_double_le_lift hGG' g) h'
  have h_loc_18856 : Specialises_1 (w ∘ Sum.inl) c := fun f hf => by
    have := hspec (rename Sum.inl f) (by rwa [aeval_rename])
    rwa [aeval_rename, Sum.elim_comp_inl] at this
  have h_loc_6177 : ∀ j ∉ S.U, aeval (w ∘ Sum.inl) (S.H j) = 0 := fun j hj => by
    have := house_zero_2 (.inl j) (by simpa [extended_variable_support] using hj)
    rwa [combined_relation_family, aeval_rename] at this
  have h_loc_21185 : polynomial_coordinate_family_condition S.U S.H (w ∘ Sum.inl) := etale S.γ K F S.U S.H (w ∘ Sum.inl) c h_loc_18856 h_loc_6177 hat.1
  let eT : Fin (card S.T) ≃ S.T := (Fintype.equivFin S.T).symm
  let a : S.U → K := fun j => w (.inl j)
  let b : Fin (card S.T) → K := fun i => w (.inr (.inl (eT i)))
  have hab : Sum.elim a b = S.exists_embedding_transcendental_image (w ∘ Sum.inl) ((w ∘ Sum.inr) ∘ Sum.inl) ∘ Equiv.sumCongr (Equiv.refl _) eT := by
    funext z
    cases z <;> rfl
  have h_loc_23180 : AlgebraicIndependent ℚ (Sum.elim a b) := by
    rw [hab]
    exact hme_109.comp _ (Equiv.injective _)
  have hbasis : IsTranscendenceBasis (gen (w ∘ Sum.inl)) b := by
    refine algebraic_independence_exchange a b (w ∘ Sum.inl) w h_loc_23180
      (fun j => IntermediateField.subset_adjoin ℚ _ ⟨j.1, rfl⟩) (fun j => ?_) hgen fun l => ?_
    · exact is_algebraic_adjoin_of_alg_of_size (h_loc_23180.comp Sum.inl Sum.inl_injective)
        (h_mem_1411 g S.γ K S.U S.H (w ∘ Sum.inl) h_loc_18029.1 (fun i _ => h_loc_18029.2.1 i) h_loc_21185 j)
    · rw [hab] at h_loc_23180 ⊢
      exact is_algebraic_adjoin_of_alg_of_size h_loc_23180 (alg_of_size_comp_equiv _ (hsize l))
  obtain ⟨D, h_loc_9241, h_loc_16134⟩ := dual K (gen (w ∘ Sum.inl)) _ b hbasis
  have hfg : (⊤ : IntermediateField (gen (w ∘ Sum.inl)) K).FG := by
    have htop : IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w) = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have hle : gen w ≤ (IntermediateField.adjoin (gen (w ∘ Sum.inl)) (Set.range w)).restrictScalars ℚ :=
        IntermediateField.adjoin_le_iff.mpr (IntermediateField.subset_adjoin _ _)
      exact hle (by rw [hgen]; trivial)
    rw [← htop]
    exact IntermediateField.fg_adjoin_of_finite (Set.finite_range w)
  let X : FieldWithFinitelyGeneratedSubfield :=
    { K := K, κ := gen (w ∘ Sum.inl), local_field_condition_5 := IntermediateField.fg_adjoin_of_finite (Set.finite_range _),
      fg := hfg, s := card S.T, T := b, basis := hbasis, D := D, vertical := h_loc_9241, dual := h_loc_16134 }
  refine ⟨X, w ∘ Sum.inl, w ∘ Sum.inr, eT, fun i => rfl, ⟨hme_109, rfl, ?_, ?_, ?_⟩, ?_, fun i => ?_⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hgen
  · have hU : card S.U ≤ card S.γ := by
      rw [Fintype.card_coe]
      exact S.U.card_le_univ
    have hT : card S.T ≤ card σ := by
      rw [Fintype.card_coe]
      exact S.T.card_le_univ
    have h5 := five_mul_le_lift hGG' g
    have := h_loc_18029.1
    simp only [Fintype.card_sum] at hcard ⊢
    show card S.U + card S.T + card S.γ + (card σ + card ν) + card S.T ≤ G' g
    omega
  · exact ⟨fun j => hsize _, fun l => hsize _, fun i => hsize _⟩
  · rw [Sum.elim_comp_inl_inr]
    exact hspec
  · have := house_zero_2 (.inr (.inr i)) (by simp [extended_variable_support])
    rwa [combined_relation_family, aeval_rename] at this

end w_arith.V.EffectiveForm_1.Field
