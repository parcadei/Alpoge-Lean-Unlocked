module

public import P.VariableConditionExtend_M12880

@[expose] public section

open Finset
noncomputable section
namespace Ari_102.FiniteConfigurations.MatrixIntegration
variable {A B : Type}

structure WeightlessPointMass (e : Moc_101 A) (φ : A → ∀ l, e.X l) : Prop where
  one : ∀ ω, e.T ω (φ ω) = 1
  zero : ∀ ω z, z ≠ φ ω → e.T ω z = 0
  wt : ∀ l x, e.wt l x = 0

namespace WeightlessPointMass
variable {e e' : Moc_101 A} {f : Moc_101 B} {φ : A → ∀ l, e.X l} {φ' : A → ∀ l, e'.X l} {ψ : B → ∀ l, f.X l}

theorem norm_sum_le_homogeneous_card (h : WeightlessPointMass e φ) (x) : e.norm_sum_le_homogeneous_card x = e.wei_121 := by simp [Moc_101.norm_sum_le_homogeneous_card, h.wt]

theorem eq_of_point_mass_ne_zero (h : WeightlessPointMass e φ) {ω x} (hx : e.T ω x ≠ 0) : x = φ ω := by
  by_contra hn
  exact hx (h.zero ω x hn)

theorem prime_degree_bounds_map_cast_int_matrix (h : WeightlessPointMass e φ) (h' : WeightlessPointMass e' φ') (hd : ∀ l, e.d l = 0 ∨ ∃ l', e'.d l' = e.d l) (hw : e.wei_121 ≤ e'.wei_121)
    (hφ : ∀ l ω ω', (∀ l', e'.d l' = e.d l → φ' ω l' = φ' ω' l') → φ ω l = φ ω' l) : e.labelled_configuration_relation e' := by
  classical
  let P : Finset double_block_equiv := univ.image e.d ∪ univ.image e'.d
  let S : CommonPlacement ℚ e.X e'.X e.d e'.d :=
    { Z := P
      place := Subtype.val
      p l := ⟨e.d l, mem_union_left _ (mem_image_of_mem _ (mem_univ l))⟩
      p' l := ⟨e'.d l, mem_union_right _ (mem_image_of_mem _ (mem_univ l))⟩
      hp _ := rfl
      hp' _ := rfl
      A z x x' := if ∃ ω, (∀ l, e.d l = z → x l = φ ω l) ∧ ∀ l, e'.d l = z → x' l = φ' ω l then 1 else 0
      loc z x₁ x₂ x₁' x₂' h₁ h₂ := by
        refine if_congr (exists_congr fun ω => and_congr ?_ ?_) rfl rfl
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₁ l (Subtype.ext hl)]
        · exact forall_congr' fun l => imp_congr_right fun hl => by rw [h₂ l (Subtype.ext hl)] }
  refine Relation.ReflTransGen.single ⟨hd, S, fun ω x => ?_, fun _ _ _ _ _ => by rwa [h.norm_sum_le_homogeneous_card, h'.norm_sum_le_homogeneous_card]⟩
  rw [Finset.sum_eq_single (φ' ω) (fun x' _ hx' => by rw [h'.zero ω x' hx', mul_zero]) (by simp), h'.one, mul_one]
  by_cases hx : x = φ ω
  · rw [hx, h.one]
    exact (Finset.prod_eq_one fun z _ => ite_eq_left ⟨ω, fun _ _ => rfl, fun _ _ => rfl⟩).symm
  · rw [h.zero ω x hx]
    obtain ⟨l, hl⟩ := Function.ne_iff.1 hx
    refine (Finset.prod_eq_zero (mem_univ (S.p l)) (ite_eq_right ?_)).symm
    rintro ⟨ω', h₁, h₂⟩
    exact hl ((h₁ l rfl).trans (hφ l ω ω' h₂).symm)

theorem exi_108 (h : WeightlessPointMass e φ) (g : B → A) : WeightlessPointMass (e.exi_108 g) fun b => φ (g b) :=
  ⟨fun _ => h.one _, fun _ => h.zero _, h.wt⟩

theorem mul (h : WeightlessPointMass e φ) (h' : WeightlessPointMass f ψ) :
    WeightlessPointMass (e.mul f) fun ω => Sum.rec (φ ω.1) (ψ ω.2) where
  one ω := by
    change e.T ω.1 (φ ω.1) * f.T ω.2 (ψ ω.2) = 1
    rw [h.one, h'.one, mul_one]
  zero ω z hz := by
    change e.T ω.1 (fun l => z (.inl l)) * f.T ω.2 (fun l => z (.inr l)) = 0
    by_contra hn
    refine hz (funext fun l => ?_)
    rcases l with l | l
    · exact congrFun (h.eq_of_point_mass_ne_zero (left_ne_zero_of_mul hn)) l
    · exact congrFun (h'.eq_of_point_mass_ne_zero (right_ne_zero_of_mul hn)) l
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, h'.wt l x]

theorem weightless_point_mass_sum [Fintype A] (h : WeightlessPointMass e φ) {Q : Type} [Fintype Q] (M : Q → Type) [∀ p, Fintype (M p)]
    (scaled_pair_sum : ∀ p, A → M p) (q : Q → double_block_equiv) : WeightlessPointMass (e.weightless_point_mass_sum M scaled_pair_sum q) fun ω => Sum.rec (φ ω) fun p => scaled_pair_sum p ω where
  one ω := (ite_eq_left fun _ => rfl).trans (h.one ω)
  zero ω z hz := by
    by_contra hn
    simp only [Moc_101.weightless_point_mass_sum, ite_eq_right_iff, Classical.not_imp] at hn
    refine hz (funext fun l => ?_)
    rcases l with l | p
    · exact congrFun (h.eq_of_point_mass_ne_zero hn.2) l
    · exact hn.1 p
  wt l x := by
    rcases l with l | l
    exacts [h.wt l x, rfl]

end WeightlessPointMass

theorem configuration_weightless_point_mass (I : Finset indexed_three_by_three_matrix) (j : ℕ) (x : configuration_space indexed_three_by_three_matrix) (E : Finset ℝ) :
    WeightlessPointMass (configuration_transfer I j x E) fun ω => Option.rec ω fun e => ω.scaled_pair_sum (x e) where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | e
    exacts [h.1, h.2 e])
  wt _ _ := rfl

theorem weightless_product_index {q : ℕ} (n : Fin q → ℕ) (j : ℕ) (ξ : Fin q → ℝ) :
    WeightlessPointMass (product_index_transfer n j ξ) fun ω => Option.rec ω ω where
  one _ := ite_eq_left ⟨rfl, fun _ => rfl⟩
  zero ω z hz := ite_eq_right fun h => hz (funext fun l => by
    rcases l with _ | i
    exacts [h.1, h.2 i])
  wt _ _ := rfl

def SamePowerClasses [Fintype A] (e e' : Moc_101 A) : Prop := e.valuation_transfer_compatible e' ∧ e'.valuation_transfer_compatible e

theorem SamePowerClasses.up [Fintype A] {e e' : Moc_101 A} (h : SamePowerClasses e e') (c : ℝ) : SamePowerClasses (e.up c) (e'.up c) :=
  ⟨h.1.up c, h.2.up c⟩

theorem SamePowerClasses.mul [Fintype A] [Fintype B] {e e' : Moc_101 A} {f f' : Moc_101 B} (h : SamePowerClasses e e') (h' : SamePowerClasses f f') :
    SamePowerClasses (e.mul f) (e'.mul f') := ⟨h.1.mul h'.1, h.2.mul h'.2⟩

theorem matrix_comparison_of_same_power_classes [Fintype A] {ι κ : Type} [Fintype ι] [Fintype κ] (F : Flat) {s G : ℝ} (hG : 0 < G)
    {b b' : κ → Moc_101 A} {a a' : ι → Moc_101 A} (hb : ∀ k, SamePowerClasses (b k) (b' k)) (ha : ∀ i, SamePowerClasses (a i) (a' i))
    (m : Matrix κ ι ℚ) : (homogeneous_zero_of_linear_tests s b a m).ex F G = (homogeneous_zero_of_linear_tests s b' a' m).ex F G :=
  le_antisymm (exponent_le_of_linear_tests F hG (fun k => (hb k).1) (fun i => (ha i).1) m)
    (exponent_le_of_linear_tests F hG (fun k => (hb k).2) (fun i => (ha i).2) m)

end Ari_102.FiniteConfigurations.MatrixIntegration
