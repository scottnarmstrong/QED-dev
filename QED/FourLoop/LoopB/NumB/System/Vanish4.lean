/-
Copyright (c) 2026 Scott Armstrong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Armstrong
-/
module

public import QED.FourLoop.LoopB.NumB.System.Ready
public import QED.FourLoop.LoopB.NumB.System.Rows10
public import QED.FourLoop.LoopB.NumB.System.Rows11
public import QED.FourLoop.LoopB.NumB.System.Rows8
public import QED.FourLoop.LoopB.NumB.System.Rows9

/-!
# The relations of the certificates at `d = 4`, part 4

* `n_vanishes`: the form of the certificate `n` tends to zero for `d → 4`.
-/

public section

open QED.FourLoop.LoopB.NumberB QED.FourLoop.LoopB.Passage

namespace QED.FourLoop.LoopB.NumB.System

variable {bad : Finset ℝ}

theorem r1650_vanishes : (tab.r1650.full K N tab).Vanishes bad value :=
  r1650_ok.vanishes tab_ready (by decide +kernel)

theorem r1653_vanishes : (tab.r1653.full K N tab).Vanishes bad value :=
  r1653_ok.vanishes tab_ready (by decide +kernel)

theorem r1655_vanishes : (tab.r1655.full K N tab).Vanishes bad value :=
  r1655_ok.vanishes tab_ready (by decide +kernel)

theorem r1659_vanishes : (tab.r1659.full K N tab).Vanishes bad value :=
  r1659_ok.vanishes tab_ready (by decide +kernel)

theorem r1660_vanishes : (tab.r1660.full K N tab).Vanishes bad value :=
  r1660_ok.vanishes tab_ready (by decide +kernel)

theorem r1662_vanishes : (tab.r1662.full K N tab).Vanishes bad value :=
  r1662_ok.vanishes tab_ready (by decide +kernel)

theorem r1663_vanishes : (tab.r1663.full K N tab).Vanishes bad value :=
  r1663_ok.vanishes tab_ready (by decide +kernel)

theorem r1664_vanishes : (tab.r1664.full K N tab).Vanishes bad value :=
  r1664_ok.vanishes tab_ready (by decide +kernel)

theorem r1665_vanishes : (tab.r1665.full K N tab).Vanishes bad value :=
  r1665_ok.vanishes tab_ready (by decide +kernel)

theorem r1671_vanishes : (tab.r1671.full K N tab).Vanishes bad value :=
  r1671_ok.vanishes tab_ready (by decide +kernel)

theorem r1672_vanishes : (tab.r1672.full K N tab).Vanishes bad value :=
  r1672_ok.vanishes tab_ready (by decide +kernel)

theorem r1675_vanishes : (tab.r1675.full K N tab).Vanishes bad value :=
  r1675_ok.vanishes tab_ready (by decide +kernel)

theorem r1676_vanishes : (tab.r1676.full K N tab).Vanishes bad value :=
  r1676_ok.vanishes tab_ready (by decide +kernel)

theorem r1677_vanishes : (tab.r1677.full K N tab).Vanishes bad value :=
  r1677_ok.vanishes tab_ready (by decide +kernel)

theorem r1678_vanishes : (tab.r1678.full K N tab).Vanishes bad value :=
  r1678_ok.vanishes tab_ready (by decide +kernel)

theorem r1679_vanishes : (tab.r1679.full K N tab).Vanishes bad value :=
  r1679_ok.vanishes tab_ready (by decide +kernel)

theorem r1680_vanishes : (tab.r1680.full K N tab).Vanishes bad value :=
  r1680_ok.vanishes tab_ready (by decide +kernel)

theorem r1681_vanishes : (tab.r1681.full K N tab).Vanishes bad value :=
  r1681_ok.vanishes tab_ready (by decide +kernel)

theorem r1682_vanishes : (tab.r1682.full K N tab).Vanishes bad value :=
  r1682_ok.vanishes tab_ready (by decide +kernel)

theorem r1685_vanishes : (tab.r1685.full K N tab).Vanishes bad value :=
  r1685_ok.vanishes tab_ready (by decide +kernel)

theorem r1686_vanishes : (tab.r1686.full K N tab).Vanishes bad value :=
  r1686_ok.vanishes tab_ready (by decide +kernel)

theorem r1687_vanishes : (tab.r1687.full K N tab).Vanishes bad value :=
  r1687_ok.vanishes tab_ready (by decide +kernel)

theorem r1688_vanishes : (tab.r1688.full K N tab).Vanishes bad value :=
  r1688_ok.vanishes tab_ready (by decide +kernel)

theorem r1689_vanishes : (tab.r1689.full K N tab).Vanishes bad value :=
  r1689_ok.vanishes tab_ready (by decide +kernel)

theorem r1690_vanishes : (tab.r1690.full K N tab).Vanishes bad value :=
  r1690_ok.vanishes tab_ready (by decide +kernel)

theorem r1691_vanishes : (tab.r1691.full K N tab).Vanishes bad value :=
  r1691_ok.vanishes tab_ready (by decide +kernel)

theorem r1692_vanishes : (tab.r1692.full K N tab).Vanishes bad value :=
  r1692_ok.vanishes tab_ready (by decide +kernel)

theorem r1693_vanishes : (tab.r1693.full K N tab).Vanishes bad value :=
  r1693_ok.vanishes tab_ready (by decide +kernel)

theorem r1694_vanishes : (tab.r1694.full K N tab).Vanishes bad value :=
  r1694_ok.vanishes tab_ready (by decide +kernel)

theorem r1695_vanishes : (tab.r1695.full K N tab).Vanishes bad value :=
  r1695_ok.vanishes tab_ready (by decide +kernel)

theorem r1697_vanishes : (tab.r1697.full K N tab).Vanishes bad value :=
  r1697_ok.vanishes tab_ready (by decide +kernel)

theorem r1698_vanishes : (tab.r1698.full K N tab).Vanishes bad value :=
  r1698_ok.vanishes tab_ready (by decide +kernel)

theorem r1699_vanishes : (tab.r1699.full K N tab).Vanishes bad value :=
  r1699_ok.vanishes tab_ready (by decide +kernel)

theorem r1700_vanishes : (tab.r1700.full K N tab).Vanishes bad value :=
  r1700_ok.vanishes tab_ready (by decide +kernel)

theorem r1701_vanishes : (tab.r1701.full K N tab).Vanishes bad value :=
  r1701_ok.vanishes tab_ready (by decide +kernel)

theorem r1702_vanishes : (tab.r1702.full K N tab).Vanishes bad value :=
  r1702_ok.vanishes tab_ready (by decide +kernel)

theorem r1703_vanishes : (tab.r1703.full K N tab).Vanishes bad value :=
  r1703_ok.vanishes tab_ready (by decide +kernel)

theorem r1704_vanishes : (tab.r1704.full K N tab).Vanishes bad value :=
  r1704_ok.vanishes tab_ready (by decide +kernel)

theorem r1705_vanishes : (tab.r1705.full K N tab).Vanishes bad value :=
  r1705_ok.vanishes tab_ready (by decide +kernel)

theorem r1706_vanishes : (tab.r1706.full K N tab).Vanishes bad value :=
  r1706_ok.vanishes tab_ready (by decide +kernel)

theorem r1707_vanishes : (tab.r1707.full K N tab).Vanishes bad value :=
  r1707_ok.vanishes tab_ready (by decide +kernel)

theorem r1708_vanishes : (tab.r1708.full K N tab).Vanishes bad value :=
  r1708_ok.vanishes tab_ready (by decide +kernel)

theorem r1709_vanishes : (tab.r1709.full K N tab).Vanishes bad value :=
  r1709_ok.vanishes tab_ready (by decide +kernel)

theorem r1711_vanishes : (tab.r1711.full K N tab).Vanishes bad value :=
  r1711_ok.vanishes tab_ready (by decide +kernel)

theorem r1712_vanishes : (tab.r1712.full K N tab).Vanishes bad value :=
  r1712_ok.vanishes tab_ready (by decide +kernel)

theorem r1722_vanishes : (tab.r1722.full K N tab).Vanishes bad value :=
  r1722_ok.vanishes tab_ready (by decide +kernel)

theorem r1723_vanishes : (tab.r1723.full K N tab).Vanishes bad value :=
  r1723_ok.vanishes tab_ready (by decide +kernel)

theorem r1724_vanishes : (tab.r1724.full K N tab).Vanishes bad value :=
  r1724_ok.vanishes tab_ready (by decide +kernel)

theorem r1725_vanishes : (tab.r1725.full K N tab).Vanishes bad value :=
  r1725_ok.vanishes tab_ready (by decide +kernel)

theorem r1726_vanishes : (tab.r1726.full K N tab).Vanishes bad value :=
  r1726_ok.vanishes tab_ready (by decide +kernel)

theorem r1727_vanishes : (tab.r1727.full K N tab).Vanishes bad value :=
  r1727_ok.vanishes tab_ready (by decide +kernel)

theorem r1729_vanishes : (tab.r1729.full K N tab).Vanishes bad value :=
  r1729_ok.vanishes tab_ready (by decide +kernel)

theorem r1730_vanishes : (tab.r1730.full K N tab).Vanishes bad value :=
  r1730_ok.vanishes tab_ready (by decide +kernel)

theorem r1731_vanishes : (tab.r1731.full K N tab).Vanishes bad value :=
  r1731_ok.vanishes tab_ready (by decide +kernel)

theorem r1732_vanishes : (tab.r1732.full K N tab).Vanishes bad value :=
  r1732_ok.vanishes tab_ready (by decide +kernel)

theorem r1733_vanishes : (tab.r1733.full K N tab).Vanishes bad value :=
  r1733_ok.vanishes tab_ready (by decide +kernel)

theorem r1734_vanishes : (tab.r1734.full K N tab).Vanishes bad value :=
  r1734_ok.vanishes tab_ready (by decide +kernel)

theorem r1735_vanishes : (tab.r1735.full K N tab).Vanishes bad value :=
  r1735_ok.vanishes tab_ready (by decide +kernel)

theorem r1736_vanishes : (tab.r1736.full K N tab).Vanishes bad value :=
  r1736_ok.vanishes tab_ready (by decide +kernel)

theorem r1737_vanishes : (tab.r1737.full K N tab).Vanishes bad value :=
  r1737_ok.vanishes tab_ready (by decide +kernel)

theorem r1739_vanishes : (tab.r1739.full K N tab).Vanishes bad value :=
  r1739_ok.vanishes tab_ready (by decide +kernel)

theorem r1740_vanishes : (tab.r1740.full K N tab).Vanishes bad value :=
  r1740_ok.vanishes tab_ready (by decide +kernel)

theorem r1747_vanishes : (tab.r1747.full K N tab).Vanishes bad value :=
  r1747_ok.vanishes tab_ready (by decide +kernel)

theorem r1748_vanishes : (tab.r1748.full K N tab).Vanishes bad value :=
  r1748_ok.vanishes tab_ready (by decide +kernel)

theorem r1749_vanishes : (tab.r1749.full K N tab).Vanishes bad value :=
  r1749_ok.vanishes tab_ready (by decide +kernel)

theorem r1750_vanishes : (tab.r1750.full K N tab).Vanishes bad value :=
  r1750_ok.vanishes tab_ready (by decide +kernel)

theorem r1751_vanishes : (tab.r1751.full K N tab).Vanishes bad value :=
  r1751_ok.vanishes tab_ready (by decide +kernel)

theorem r1752_vanishes : (tab.r1752.full K N tab).Vanishes bad value :=
  r1752_ok.vanishes tab_ready (by decide +kernel)

theorem r1753_vanishes : (tab.r1753.full K N tab).Vanishes bad value :=
  r1753_ok.vanishes tab_ready (by decide +kernel)

theorem r1754_vanishes : (tab.r1754.full K N tab).Vanishes bad value :=
  r1754_ok.vanishes tab_ready (by decide +kernel)

theorem r1755_vanishes : (tab.r1755.full K N tab).Vanishes bad value :=
  r1755_ok.vanishes tab_ready (by decide +kernel)

theorem r1756_vanishes : (tab.r1756.full K N tab).Vanishes bad value :=
  r1756_ok.vanishes tab_ready (by decide +kernel)

theorem r1757_vanishes : (tab.r1757.full K N tab).Vanishes bad value :=
  r1757_ok.vanishes tab_ready (by decide +kernel)

theorem r1758_vanishes : (tab.r1758.full K N tab).Vanishes bad value :=
  r1758_ok.vanishes tab_ready (by decide +kernel)

theorem r1759_vanishes : (tab.r1759.full K N tab).Vanishes bad value :=
  r1759_ok.vanishes tab_ready (by decide +kernel)

theorem r1760_vanishes : (tab.r1760.full K N tab).Vanishes bad value :=
  r1760_ok.vanishes tab_ready (by decide +kernel)

theorem r1762_vanishes : (tab.r1762.full K N tab).Vanishes bad value :=
  r1762_ok.vanishes tab_ready (by decide +kernel)

theorem r1763_vanishes : (tab.r1763.full K N tab).Vanishes bad value :=
  r1763_ok.vanishes tab_ready (by decide +kernel)

theorem r1764_vanishes : (tab.r1764.full K N tab).Vanishes bad value :=
  r1764_ok.vanishes tab_ready (by decide +kernel)

theorem r1765_vanishes : (tab.r1765.full K N tab).Vanishes bad value :=
  r1765_ok.vanishes tab_ready (by decide +kernel)

theorem r1766_vanishes : (tab.r1766.full K N tab).Vanishes bad value :=
  r1766_ok.vanishes tab_ready (by decide +kernel)

theorem r1767_vanishes : (tab.r1767.full K N tab).Vanishes bad value :=
  r1767_ok.vanishes tab_ready (by decide +kernel)

theorem r1768_vanishes : (tab.r1768.full K N tab).Vanishes bad value :=
  r1768_ok.vanishes tab_ready (by decide +kernel)

theorem r1769_vanishes : (tab.r1769.full K N tab).Vanishes bad value :=
  r1769_ok.vanishes tab_ready (by decide +kernel)

theorem r1770_vanishes : (tab.r1770.full K N tab).Vanishes bad value :=
  r1770_ok.vanishes tab_ready (by decide +kernel)

theorem r1774_vanishes : (tab.r1774.full K N tab).Vanishes bad value :=
  r1774_ok.vanishes tab_ready (by decide +kernel)

theorem r1775_vanishes : (tab.r1775.full K N tab).Vanishes bad value :=
  r1775_ok.vanishes tab_ready (by decide +kernel)

theorem r1777_vanishes : (tab.r1777.full K N tab).Vanishes bad value :=
  r1777_ok.vanishes tab_ready (by decide +kernel)

theorem r1779_vanishes : (tab.r1779.full K N tab).Vanishes bad value :=
  r1779_ok.vanishes tab_ready (by decide +kernel)

theorem r1782_vanishes : (tab.r1782.full K N tab).Vanishes bad value :=
  r1782_ok.vanishes tab_ready (by decide +kernel)

theorem r1785_vanishes : (tab.r1785.full K N tab).Vanishes bad value :=
  r1785_ok.vanishes tab_ready (by decide +kernel)

theorem r1786_vanishes : (tab.r1786.full K N tab).Vanishes bad value :=
  r1786_ok.vanishes tab_ready (by decide +kernel)

theorem r1787_vanishes : (tab.r1787.full K N tab).Vanishes bad value :=
  r1787_ok.vanishes tab_ready (by decide +kernel)

theorem r1789_vanishes : (tab.r1789.full K N tab).Vanishes bad value :=
  r1789_ok.vanishes tab_ready (by decide +kernel)

theorem r1790_vanishes : (tab.r1790.full K N tab).Vanishes bad value :=
  r1790_ok.vanishes tab_ready (by decide +kernel)

theorem r1791_vanishes : (tab.r1791.full K N tab).Vanishes bad value :=
  r1791_ok.vanishes tab_ready (by decide +kernel)

theorem r1792_vanishes : (tab.r1792.full K N tab).Vanishes bad value :=
  r1792_ok.vanishes tab_ready (by decide +kernel)

theorem r1793_vanishes : (tab.r1793.full K N tab).Vanishes bad value :=
  r1793_ok.vanishes tab_ready (by decide +kernel)

theorem r1794_vanishes : (tab.r1794.full K N tab).Vanishes bad value :=
  r1794_ok.vanishes tab_ready (by decide +kernel)

theorem r1795_vanishes : (tab.r1795.full K N tab).Vanishes bad value :=
  r1795_ok.vanishes tab_ready (by decide +kernel)

theorem r1796_vanishes : (tab.r1796.full K N tab).Vanishes bad value :=
  r1796_ok.vanishes tab_ready (by decide +kernel)

theorem r1797_vanishes : (tab.r1797.full K N tab).Vanishes bad value :=
  r1797_ok.vanishes tab_ready (by decide +kernel)

theorem r1798_vanishes : (tab.r1798.full K N tab).Vanishes bad value :=
  r1798_ok.vanishes tab_ready (by decide +kernel)

theorem r1799_vanishes : (tab.r1799.full K N tab).Vanishes bad value :=
  r1799_ok.vanishes tab_ready (by decide +kernel)

theorem r1800_vanishes : (tab.r1800.full K N tab).Vanishes bad value :=
  r1800_ok.vanishes tab_ready (by decide +kernel)

theorem r1801_vanishes : (tab.r1801.full K N tab).Vanishes bad value :=
  r1801_ok.vanishes tab_ready (by decide +kernel)

theorem r1802_vanishes : (tab.r1802.full K N tab).Vanishes bad value :=
  r1802_ok.vanishes tab_ready (by decide +kernel)

theorem r1803_vanishes : (tab.r1803.full K N tab).Vanishes bad value :=
  r1803_ok.vanishes tab_ready (by decide +kernel)

theorem r1804_vanishes : (tab.r1804.full K N tab).Vanishes bad value :=
  r1804_ok.vanishes tab_ready (by decide +kernel)

theorem r1805_vanishes : (tab.r1805.full K N tab).Vanishes bad value :=
  r1805_ok.vanishes tab_ready (by decide +kernel)

theorem r1806_vanishes : (tab.r1806.full K N tab).Vanishes bad value :=
  r1806_ok.vanishes tab_ready (by decide +kernel)

theorem r1807_vanishes : (tab.r1807.full K N tab).Vanishes bad value :=
  r1807_ok.vanishes tab_ready (by decide +kernel)

theorem r1808_vanishes : (tab.r1808.full K N tab).Vanishes bad value :=
  r1808_ok.vanishes tab_ready (by decide +kernel)

theorem r1809_vanishes : (tab.r1809.full K N tab).Vanishes bad value :=
  r1809_ok.vanishes tab_ready (by decide +kernel)

theorem r1810_vanishes : (tab.r1810.full K N tab).Vanishes bad value :=
  r1810_ok.vanishes tab_ready (by decide +kernel)

theorem r1811_vanishes : (tab.r1811.full K N tab).Vanishes bad value :=
  r1811_ok.vanishes tab_ready (by decide +kernel)

theorem r1812_vanishes : (tab.r1812.full K N tab).Vanishes bad value :=
  r1812_ok.vanishes tab_ready (by decide +kernel)

theorem r1813_vanishes : (tab.r1813.full K N tab).Vanishes bad value :=
  r1813_ok.vanishes tab_ready (by decide +kernel)

theorem r1814_vanishes : (tab.r1814.full K N tab).Vanishes bad value :=
  r1814_ok.vanishes tab_ready (by decide +kernel)

theorem r1816_vanishes : (tab.r1816.full K N tab).Vanishes bad value :=
  r1816_ok.vanishes tab_ready (by decide +kernel)

theorem r1817_vanishes : (tab.r1817.full K N tab).Vanishes bad value :=
  r1817_ok.vanishes tab_ready (by decide +kernel)

theorem r1818_vanishes : (tab.r1818.full K N tab).Vanishes bad value :=
  r1818_ok.vanishes tab_ready (by decide +kernel)

theorem r1821_vanishes : (tab.r1821.full K N tab).Vanishes bad value :=
  r1821_ok.vanishes tab_ready (by decide +kernel)

theorem r1822_vanishes : (tab.r1822.full K N tab).Vanishes bad value :=
  r1822_ok.vanishes tab_ready (by decide +kernel)

theorem r1823_vanishes : (tab.r1823.full K N tab).Vanishes bad value :=
  r1823_ok.vanishes tab_ready (by decide +kernel)

theorem r1824_vanishes : (tab.r1824.full K N tab).Vanishes bad value :=
  r1824_ok.vanishes tab_ready (by decide +kernel)

theorem r1825_vanishes : (tab.r1825.full K N tab).Vanishes bad value :=
  r1825_ok.vanishes tab_ready (by decide +kernel)

theorem r1826_vanishes : (tab.r1826.full K N tab).Vanishes bad value :=
  r1826_ok.vanishes tab_ready (by decide +kernel)

theorem r1827_vanishes : (tab.r1827.full K N tab).Vanishes bad value :=
  r1827_ok.vanishes tab_ready (by decide +kernel)

theorem r1828_vanishes : (tab.r1828.full K N tab).Vanishes bad value :=
  r1828_ok.vanishes tab_ready (by decide +kernel)

theorem r1829_vanishes : (tab.r1829.full K N tab).Vanishes bad value :=
  r1829_ok.vanishes tab_ready (by decide +kernel)

theorem r1830_vanishes : (tab.r1830.full K N tab).Vanishes bad value :=
  r1830_ok.vanishes tab_ready (by decide +kernel)

theorem r1831_vanishes : (tab.r1831.full K N tab).Vanishes bad value :=
  r1831_ok.vanishes tab_ready (by decide +kernel)

theorem r1832_vanishes : (tab.r1832.full K N tab).Vanishes bad value :=
  r1832_ok.vanishes tab_ready (by decide +kernel)

theorem r1833_vanishes : (tab.r1833.full K N tab).Vanishes bad value :=
  r1833_ok.vanishes tab_ready (by decide +kernel)

theorem r1834_vanishes : (tab.r1834.full K N tab).Vanishes bad value :=
  r1834_ok.vanishes tab_ready (by decide +kernel)

theorem r1835_vanishes : (tab.r1835.full K N tab).Vanishes bad value :=
  r1835_ok.vanishes tab_ready (by decide +kernel)

theorem r1836_vanishes : (tab.r1836.full K N tab).Vanishes bad value :=
  r1836_ok.vanishes tab_ready (by decide +kernel)

theorem r1837_vanishes : (tab.r1837.full K N tab).Vanishes bad value :=
  r1837_ok.vanishes tab_ready (by decide +kernel)

theorem r1838_vanishes : (tab.r1838.full K N tab).Vanishes bad value :=
  r1838_ok.vanishes tab_ready (by decide +kernel)

theorem r1839_vanishes : (tab.r1839.full K N tab).Vanishes bad value :=
  r1839_ok.vanishes tab_ready (by decide +kernel)

theorem r1840_vanishes : (tab.r1840.full K N tab).Vanishes bad value :=
  r1840_ok.vanishes tab_ready (by decide +kernel)

theorem r1841_vanishes : (tab.r1841.full K N tab).Vanishes bad value :=
  r1841_ok.vanishes tab_ready (by decide +kernel)

theorem r1842_vanishes : (tab.r1842.full K N tab).Vanishes bad value :=
  r1842_ok.vanishes tab_ready (by decide +kernel)

theorem r1843_vanishes : (tab.r1843.full K N tab).Vanishes bad value :=
  r1843_ok.vanishes tab_ready (by decide +kernel)

theorem r1844_vanishes : (tab.r1844.full K N tab).Vanishes bad value :=
  r1844_ok.vanishes tab_ready (by decide +kernel)

theorem r1845_vanishes : (tab.r1845.full K N tab).Vanishes bad value :=
  r1845_ok.vanishes tab_ready (by decide +kernel)

theorem r1846_vanishes : (tab.r1846.full K N tab).Vanishes bad value :=
  r1846_ok.vanishes tab_ready (by decide +kernel)

theorem r1848_vanishes : (tab.r1848.full K N tab).Vanishes bad value :=
  r1848_ok.vanishes tab_ready (by decide +kernel)

theorem r1850_vanishes : (tab.r1850.full K N tab).Vanishes bad value :=
  r1850_ok.vanishes tab_ready (by decide +kernel)

theorem r1851_vanishes : (tab.r1851.full K N tab).Vanishes bad value :=
  r1851_ok.vanishes tab_ready (by decide +kernel)

theorem r1852_vanishes : (tab.r1852.full K N tab).Vanishes bad value :=
  r1852_ok.vanishes tab_ready (by decide +kernel)

theorem r1853_vanishes : (tab.r1853.full K N tab).Vanishes bad value :=
  r1853_ok.vanishes tab_ready (by decide +kernel)

theorem r1854_vanishes : (tab.r1854.full K N tab).Vanishes bad value :=
  r1854_ok.vanishes tab_ready (by decide +kernel)

theorem r1855_vanishes : (tab.r1855.full K N tab).Vanishes bad value :=
  r1855_ok.vanishes tab_ready (by decide +kernel)

theorem r1856_vanishes : (tab.r1856.full K N tab).Vanishes bad value :=
  r1856_ok.vanishes tab_ready (by decide +kernel)

theorem r1857_vanishes : (tab.r1857.full K N tab).Vanishes bad value :=
  r1857_ok.vanishes tab_ready (by decide +kernel)

theorem r1858_vanishes : (tab.r1858.full K N tab).Vanishes bad value :=
  r1858_ok.vanishes tab_ready (by decide +kernel)

theorem r1859_vanishes : (tab.r1859.full K N tab).Vanishes bad value :=
  r1859_ok.vanishes tab_ready (by decide +kernel)

theorem r1860_vanishes : (tab.r1860.full K N tab).Vanishes bad value :=
  r1860_ok.vanishes tab_ready (by decide +kernel)

theorem r1863_vanishes : (tab.r1863.full K N tab).Vanishes bad value :=
  r1863_ok.vanishes tab_ready (by decide +kernel)

theorem r1864_vanishes : (tab.r1864.full K N tab).Vanishes bad value :=
  r1864_ok.vanishes tab_ready (by decide +kernel)

theorem r1865_vanishes : (tab.r1865.full K N tab).Vanishes bad value :=
  r1865_ok.vanishes tab_ready (by decide +kernel)

theorem r1866_vanishes : (tab.r1866.full K N tab).Vanishes bad value :=
  r1866_ok.vanishes tab_ready (by decide +kernel)

theorem r1867_vanishes : (tab.r1867.full K N tab).Vanishes bad value :=
  r1867_ok.vanishes tab_ready (by decide +kernel)

theorem r1868_vanishes : (tab.r1868.full K N tab).Vanishes bad value :=
  r1868_ok.vanishes tab_ready (by decide +kernel)

theorem r1869_vanishes : (tab.r1869.full K N tab).Vanishes bad value :=
  r1869_ok.vanishes tab_ready (by decide +kernel)

theorem r1870_vanishes : (tab.r1870.full K N tab).Vanishes bad value :=
  r1870_ok.vanishes tab_ready (by decide +kernel)

theorem r1871_vanishes : (tab.r1871.full K N tab).Vanishes bad value :=
  r1871_ok.vanishes tab_ready (by decide +kernel)

theorem r1872_vanishes : (tab.r1872.full K N tab).Vanishes bad value :=
  r1872_ok.vanishes tab_ready (by decide +kernel)

theorem r1873_vanishes : (tab.r1873.full K N tab).Vanishes bad value :=
  r1873_ok.vanishes tab_ready (by decide +kernel)

theorem r1874_vanishes : (tab.r1874.full K N tab).Vanishes bad value :=
  r1874_ok.vanishes tab_ready (by decide +kernel)

theorem r1875_vanishes : (tab.r1875.full K N tab).Vanishes bad value :=
  r1875_ok.vanishes tab_ready (by decide +kernel)

theorem r1877_vanishes : (tab.r1877.full K N tab).Vanishes bad value :=
  r1877_ok.vanishes tab_ready (by decide +kernel)

theorem r1878_vanishes : (tab.r1878.full K N tab).Vanishes bad value :=
  r1878_ok.vanishes tab_ready (by decide +kernel)

theorem r1879_vanishes : (tab.r1879.full K N tab).Vanishes bad value :=
  r1879_ok.vanishes tab_ready (by decide +kernel)

theorem r1880_vanishes : (tab.r1880.full K N tab).Vanishes bad value :=
  r1880_ok.vanishes tab_ready (by decide +kernel)

theorem r1881_vanishes : (tab.r1881.full K N tab).Vanishes bad value :=
  r1881_ok.vanishes tab_ready (by decide +kernel)

theorem r1882_vanishes : (tab.r1882.full K N tab).Vanishes bad value :=
  r1882_ok.vanishes tab_ready (by decide +kernel)

theorem r1883_vanishes : (tab.r1883.full K N tab).Vanishes bad value :=
  r1883_ok.vanishes tab_ready (by decide +kernel)

theorem r1884_vanishes : (tab.r1884.full K N tab).Vanishes bad value :=
  r1884_ok.vanishes tab_ready (by decide +kernel)

theorem r1885_vanishes : (tab.r1885.full K N tab).Vanishes bad value :=
  r1885_ok.vanishes tab_ready (by decide +kernel)

theorem r1886_vanishes : (tab.r1886.full K N tab).Vanishes bad value :=
  r1886_ok.vanishes tab_ready (by decide +kernel)

theorem r1887_vanishes : (tab.r1887.full K N tab).Vanishes bad value :=
  r1887_ok.vanishes tab_ready (by decide +kernel)

theorem r1888_vanishes : (tab.r1888.full K N tab).Vanishes bad value :=
  r1888_ok.vanishes tab_ready (by decide +kernel)

theorem r1889_vanishes : (tab.r1889.full K N tab).Vanishes bad value :=
  r1889_ok.vanishes tab_ready (by decide +kernel)

theorem r1890_vanishes : (tab.r1890.full K N tab).Vanishes bad value :=
  r1890_ok.vanishes tab_ready (by decide +kernel)

theorem r1891_vanishes : (tab.r1891.full K N tab).Vanishes bad value :=
  r1891_ok.vanishes tab_ready (by decide +kernel)

theorem r1892_vanishes : (tab.r1892.full K N tab).Vanishes bad value :=
  r1892_ok.vanishes tab_ready (by decide +kernel)

theorem r1893_vanishes : (tab.r1893.full K N tab).Vanishes bad value :=
  r1893_ok.vanishes tab_ready (by decide +kernel)

theorem r1894_vanishes : (tab.r1894.full K N tab).Vanishes bad value :=
  r1894_ok.vanishes tab_ready (by decide +kernel)

theorem r1895_vanishes : (tab.r1895.full K N tab).Vanishes bad value :=
  r1895_ok.vanishes tab_ready (by decide +kernel)

theorem r1896_vanishes : (tab.r1896.full K N tab).Vanishes bad value :=
  r1896_ok.vanishes tab_ready (by decide +kernel)

theorem r1897_vanishes : (tab.r1897.full K N tab).Vanishes bad value :=
  r1897_ok.vanishes tab_ready (by decide +kernel)

theorem r1898_vanishes : (tab.r1898.full K N tab).Vanishes bad value :=
  r1898_ok.vanishes tab_ready (by decide +kernel)

theorem r1899_vanishes : (tab.r1899.full K N tab).Vanishes bad value :=
  r1899_ok.vanishes tab_ready (by decide +kernel)

theorem r1900_vanishes : (tab.r1900.full K N tab).Vanishes bad value :=
  r1900_ok.vanishes tab_ready (by decide +kernel)

theorem r1901_vanishes : (tab.r1901.full K N tab).Vanishes bad value :=
  r1901_ok.vanishes tab_ready (by decide +kernel)

theorem r1902_vanishes : (tab.r1902.full K N tab).Vanishes bad value :=
  r1902_ok.vanishes tab_ready (by decide +kernel)

theorem r1903_vanishes : (tab.r1903.full K N tab).Vanishes bad value :=
  r1903_ok.vanishes tab_ready (by decide +kernel)

theorem r1904_vanishes : (tab.r1904.full K N tab).Vanishes bad value :=
  r1904_ok.vanishes tab_ready (by decide +kernel)

theorem r1905_vanishes : (tab.r1905.full K N tab).Vanishes bad value :=
  r1905_ok.vanishes tab_ready (by decide +kernel)

theorem r1906_vanishes : (tab.r1906.full K N tab).Vanishes bad value :=
  r1906_ok.vanishes tab_ready (by decide +kernel)

theorem r1907_vanishes : (tab.r1907.full K N tab).Vanishes bad value :=
  r1907_ok.vanishes tab_ready (by decide +kernel)

theorem r1908_vanishes : (tab.r1908.full K N tab).Vanishes bad value :=
  r1908_ok.vanishes tab_ready (by decide +kernel)

theorem r1909_vanishes : (tab.r1909.full K N tab).Vanishes bad value :=
  r1909_ok.vanishes tab_ready (by decide +kernel)

theorem r1911_vanishes : (tab.r1911.full K N tab).Vanishes bad value :=
  r1911_ok.vanishes tab_ready (by decide +kernel)

theorem r1912_vanishes : (tab.r1912.full K N tab).Vanishes bad value :=
  r1912_ok.vanishes tab_ready (by decide +kernel)

theorem r1913_vanishes : (tab.r1913.full K N tab).Vanishes bad value :=
  r1913_ok.vanishes tab_ready (by decide +kernel)

theorem r1914_vanishes : (tab.r1914.full K N tab).Vanishes bad value :=
  r1914_ok.vanishes tab_ready (by decide +kernel)

theorem r1916_vanishes : (tab.r1916.full K N tab).Vanishes bad value :=
  r1916_ok.vanishes tab_ready (by decide +kernel)

theorem r1917_vanishes : (tab.r1917.full K N tab).Vanishes bad value :=
  r1917_ok.vanishes tab_ready (by decide +kernel)

theorem r1918_vanishes : (tab.r1918.full K N tab).Vanishes bad value :=
  r1918_ok.vanishes tab_ready (by decide +kernel)

theorem r1919_vanishes : (tab.r1919.full K N tab).Vanishes bad value :=
  r1919_ok.vanishes tab_ready (by decide +kernel)

theorem r1920_vanishes : (tab.r1920.full K N tab).Vanishes bad value :=
  r1920_ok.vanishes tab_ready (by decide +kernel)

theorem r1922_vanishes : (tab.r1922.full K N tab).Vanishes bad value :=
  r1922_ok.vanishes tab_ready (by decide +kernel)

theorem r1923_vanishes : (tab.r1923.full K N tab).Vanishes bad value :=
  r1923_ok.vanishes tab_ready (by decide +kernel)

theorem r1924_vanishes : (tab.r1924.full K N tab).Vanishes bad value :=
  r1924_ok.vanishes tab_ready (by decide +kernel)

theorem r1925_vanishes : (tab.r1925.full K N tab).Vanishes bad value :=
  r1925_ok.vanishes tab_ready (by decide +kernel)

theorem r1926_vanishes : (tab.r1926.full K N tab).Vanishes bad value :=
  r1926_ok.vanishes tab_ready (by decide +kernel)

theorem r1927_vanishes : (tab.r1927.full K N tab).Vanishes bad value :=
  r1927_ok.vanishes tab_ready (by decide +kernel)

theorem r1928_vanishes : (tab.r1928.full K N tab).Vanishes bad value :=
  r1928_ok.vanishes tab_ready (by decide +kernel)

theorem r1929_vanishes : (tab.r1929.full K N tab).Vanishes bad value :=
  r1929_ok.vanishes tab_ready (by decide +kernel)

theorem r1930_vanishes : (tab.r1930.full K N tab).Vanishes bad value :=
  r1930_ok.vanishes tab_ready (by decide +kernel)

theorem r1931_vanishes : (tab.r1931.full K N tab).Vanishes bad value :=
  r1931_ok.vanishes tab_ready (by decide +kernel)

theorem r1932_vanishes : (tab.r1932.full K N tab).Vanishes bad value :=
  r1932_ok.vanishes tab_ready (by decide +kernel)

theorem r1933_vanishes : (tab.r1933.full K N tab).Vanishes bad value :=
  r1933_ok.vanishes tab_ready (by decide +kernel)

theorem r1934_vanishes : (tab.r1934.full K N tab).Vanishes bad value :=
  r1934_ok.vanishes tab_ready (by decide +kernel)

theorem r1935_vanishes : (tab.r1935.full K N tab).Vanishes bad value :=
  r1935_ok.vanishes tab_ready (by decide +kernel)

theorem r1936_vanishes : (tab.r1936.full K N tab).Vanishes bad value :=
  r1936_ok.vanishes tab_ready (by decide +kernel)

theorem r1939_vanishes : (tab.r1939.full K N tab).Vanishes bad value :=
  r1939_ok.vanishes tab_ready (by decide +kernel)

theorem r1940_vanishes : (tab.r1940.full K N tab).Vanishes bad value :=
  r1940_ok.vanishes tab_ready (by decide +kernel)

theorem r1941_vanishes : (tab.r1941.full K N tab).Vanishes bad value :=
  r1941_ok.vanishes tab_ready (by decide +kernel)

theorem r1942_vanishes : (tab.r1942.full K N tab).Vanishes bad value :=
  r1942_ok.vanishes tab_ready (by decide +kernel)

theorem r1943_vanishes : (tab.r1943.full K N tab).Vanishes bad value :=
  r1943_ok.vanishes tab_ready (by decide +kernel)

theorem r1944_vanishes : (tab.r1944.full K N tab).Vanishes bad value :=
  r1944_ok.vanishes tab_ready (by decide +kernel)

theorem r1945_vanishes : (tab.r1945.full K N tab).Vanishes bad value :=
  r1945_ok.vanishes tab_ready (by decide +kernel)

theorem r1947_vanishes : (tab.r1947.full K N tab).Vanishes bad value :=
  r1947_ok.vanishes tab_ready (by decide +kernel)

theorem r1948_vanishes : (tab.r1948.full K N tab).Vanishes bad value :=
  r1948_ok.vanishes tab_ready (by decide +kernel)

theorem r1949_vanishes : (tab.r1949.full K N tab).Vanishes bad value :=
  r1949_ok.vanishes tab_ready (by decide +kernel)

theorem r1950_vanishes : (tab.r1950.full K N tab).Vanishes bad value :=
  r1950_ok.vanishes tab_ready (by decide +kernel)

theorem r1951_vanishes : (tab.r1951.full K N tab).Vanishes bad value :=
  r1951_ok.vanishes tab_ready (by decide +kernel)

theorem r1952_vanishes : (tab.r1952.full K N tab).Vanishes bad value :=
  r1952_ok.vanishes tab_ready (by decide +kernel)

theorem r1953_vanishes : (tab.r1953.full K N tab).Vanishes bad value :=
  r1953_ok.vanishes tab_ready (by decide +kernel)

theorem r1954_vanishes : (tab.r1954.full K N tab).Vanishes bad value :=
  r1954_ok.vanishes tab_ready (by decide +kernel)

theorem r1956_vanishes : (tab.r1956.full K N tab).Vanishes bad value :=
  r1956_ok.vanishes tab_ready (by decide +kernel)

theorem r1957_vanishes : (tab.r1957.full K N tab).Vanishes bad value :=
  r1957_ok.vanishes tab_ready (by decide +kernel)

theorem r1958_vanishes : (tab.r1958.full K N tab).Vanishes bad value :=
  r1958_ok.vanishes tab_ready (by decide +kernel)

theorem r1959_vanishes : (tab.r1959.full K N tab).Vanishes bad value :=
  r1959_ok.vanishes tab_ready (by decide +kernel)

theorem r1960_vanishes : (tab.r1960.full K N tab).Vanishes bad value :=
  r1960_ok.vanishes tab_ready (by decide +kernel)

end QED.FourLoop.LoopB.NumB.System
