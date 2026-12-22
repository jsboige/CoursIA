using System;
using System.IO;
using System.Linq;
using MyIA.Trading.Converter;
using SevenZip;
using Xunit;

namespace MyIA.Trading.Backtester.Tests.Utils
{
    /// <summary>
    /// Allers-retours de CompressionHelper (MyIA.Trading.Converter/CompressionHelper.cs).
    /// Les configurations par défaut demandent SevenZipSharp en écriture et SevenZipExtractor
    /// en lecture, qui ne se chargent que sous Windows : hors de Windows, SharpCompress prend
    /// leur place, et les mêmes archives doivent s'écrire et se relire.
    /// </summary>
    public sealed class CompressionHelperTests
    {
        private static readonly byte[] Content =
            Enumerable.Range(0, 50_000).Select(i => (byte)(i * i % 251)).ToArray();

        [Theory]
        [InlineData("7z")]
        [InlineData("zip")]
        public void DefaultLibraries_RoundTrip(string extension)
        {
            RoundTrip(extension, CompressionLibrary.SevenZipSharp, CompressionLibrary.SevenZipExtractor);
        }

        [Theory]
        [InlineData("7z")]
        [InlineData("lz4")]
        [InlineData("zip")]
        [InlineData("gz")]
        [InlineData("tar")]
        public void SharpCompress_RoundTrip(string extension)
        {
            var innerFileName = RoundTrip(extension, CompressionLibrary.SharpCompress, CompressionLibrary.SharpCompress);

            // TradeConverter choisit le désérialiseur d'après l'extension de ce nom.
            Assert.Equal("trades.bin", innerFileName);
        }

        [Fact]
        public void EffectiveLibrary_IsTheRequestedOneOnWindowsOnly()
        {
            var config = new CompressionConfig { Library = CompressionLibrary.SevenZipSharp };

            var expected = OperatingSystem.IsWindows()
                ? CompressionLibrary.SevenZipSharp
                : CompressionLibrary.SharpCompress;

            Assert.Equal(expected, config.GetEffectiveLibrary());
        }

        [Fact]
        public void SevenZipExtractor_StillRefusesToCompress()
        {
            var config = new CompressionConfig { Library = CompressionLibrary.SevenZipExtractor };

            Assert.Throws<ArgumentOutOfRangeException>(() =>
                new MemoryStream(Content).CompressSingleFile(
                    new MemoryStream(), "trades.bin", config, InputArchiveFormat.SevenZip));
        }

        private static string RoundTrip(string extension, CompressionLibrary writer, CompressionLibrary reader)
        {
            Assert.True(extension.IsCompressedExtension(out var format));
            var path = Path.GetTempFileName();
            try
            {
                using (var archive = File.Create(path))
                {
                    var config = new CompressionConfig { Library = writer, Level = CompressionLevel.Normal };
                    new MemoryStream(Content).CompressSingleFile(archive, "trades.bin", config, format);
                }

                using (var archive = File.OpenRead(path))
                using (var restored = archive.DecompressSingleFile(
                    out var innerFileName, new CompressionConfig { Library = reader }, format))
                {
                    using var copy = new MemoryStream();
                    restored.CopyTo(copy);
                    Assert.Equal(Content, copy.ToArray());
                    return innerFileName;
                }
            }
            finally
            {
                File.Delete(path);
            }
        }
    }
}
