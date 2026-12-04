import GoldbachChowla.Basic.Arithmetic

set_option autoImplicit false
namespace GoldbachChowla

def EventuallyEven (P : ℕ → Prop) : Prop :=
  ∃ N₀ : ℕ, ∀ N ≥ N₀, Even N → P N

theorem EventuallyEven.mono {P Q : ℕ → Prop} (hP : EventuallyEven P)
    (hPQ : ∀ N, P N → Q N) : EventuallyEven Q := by
  obtain ⟨N₀, h⟩ := hP
  exact ⟨N₀, fun N hN he => hPQ N (h N hN he)⟩

theorem EventuallyEven.and {P Q : ℕ → Prop}
    (hp : EventuallyEven P) (hq : EventuallyEven Q) :
    EventuallyEven (fun N => P N ∧ Q N) := by
  obtain ⟨a, ha⟩ := hp
  obtain ⟨b, hb⟩ := hq
  exact ⟨max a b, fun N hN he =>
    ⟨ha N (le_trans (le_max_left _ _) hN) he,
      hb N (le_trans (le_max_right _ _) hN) he⟩⟩

theorem eventuallyEven_ge (a : ℕ) : EventuallyEven (fun N => a ≤ N) :=
  ⟨a, fun _ h _ => h⟩

end GoldbachChowla
